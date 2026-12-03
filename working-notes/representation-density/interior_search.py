"""Numerical exploration by Nesterov--Todd predictor/corrector; never used by the verifier."""
import sys
import time
import numpy as np
from scipy.linalg import cholesky, eigh, solve_triangular
from scipy.sparse import coo_matrix, bmat
from scipy.sparse.linalg import splu

class Problem:
    def __init__(self,d):
        self.d=d
        c=np.ones(d+1)
        for i in range(1,d+1): c[i]=c[i-1]*(1-.5/i)
        scale=np.rint(128/np.sqrt(c))/128
        T=[[(i,k-i) for i in range(k//2+1)] for k in range(d+1)]
        J=[[(i+g,i) for i in range((d-g)//2+1)] for g in range(d+1)]
        maps=[];self.off=[];self.sides=[];start=0
        primal=[];rows=[]; cols=[]; data=[]; ptr=[]
        def add(row,col,v): rows.append(row);cols.append(col);data.append(v)
        for k,p in enumerate(T):
            n=len(p);ii,jj=np.triu_indices(n)
            ix=np.zeros((n,n),int)
            ix[ii,jj]=ix[jj,ii]=np.arange(start,start+len(ii))
            start+=len(ii);ptr.append(ix);maps.append(ix)
            self.off.append(np.zeros((n,n)))
            h=np.array([1. if s==t else 2. for s,t in p])
            sc=np.array([scale[s]*scale[t] for s,t in p]); mul=h/sc
            wick=np.diag([(2 if s==t else 1)*c[s]*c[t]*sc[i]**2 for i,(s,t) in enumerate(p)])
            primal.extend(wick[ii,jj])
            if k>0:
                for i,j in zip(ii,jj):add(k-1,ix[i,j],mul[i]*mul[j]*(2 if i!=j else 1))
                add(k-1,0,-1.)
            for i in range(n):add(d,ix[i,i],.1*(31/32)**k*h[i]/sc[i]**2)
        for g,Tg in enumerate(J):
            ix=np.array([[ptr[s+w][min(s,w),min(t,v)] for v,w in Tg] for s,t in Tg])
            maps.append(ix)
            cc=np.array([scale[s]**2*c[s] for s,t in Tg])
            self.off.append(-np.outer(cc,cc) if g==0 else np.zeros(ix.shape))
        maps.append(np.array([[start]]));self.off.append(np.array([[0.]]))
        self.n=start+1
        add(d,0,-3.2);add(d,start,1.)
        self.E=coo_matrix((data,(rows,cols)),shape=(d+1,self.n)).tocsc()
        primal.append(0.)
        self.x=np.array(primal);self.x[-1]=-(self.E@self.x)[-1]
        self.maps=maps;self.sides=[len(v) for v in maps]
        self.cost=np.zeros(self.n);self.cost[0]=1.
        self.Z=[np.eye(n) for n in self.sides]
        # A fixed sparse scatter plan for block Hessians.
        ixr=[];ixc=[];self.inds=[]
        for ix in maps:
            i,j=np.triu_indices(len(ix)); a=ix[i,j]
            self.inds.append((i,j,np.where(i==j,1.,2.)))
            ixr.append(np.repeat(a,len(a)));ixc.append(np.tile(a,len(a)))
        self.rows=np.concatenate(ixr);self.cols=np.concatenate(ixc)

    def solve(self,steps,path,tol):
        n=self.n; total=sum(self.sides)
        for step in range(steps):
            timer=time.monotonic()
            X=[self.x[ix]+o for ix,o in zip(self.maps,self.off)]
            Z=self.Z
            mu=sum(np.einsum('ij,ij->',x,z) for x,z in zip(X,Z))/total
            ci=[];cs=[];ev=[];Ls_inv=[];parts=[]
            def symmetric(a):return (a+a.T)*.5
            for x,z,(i,j,m) in zip(X,Z,self.inds):
                # x=L L^T. In the rotating coordinates D=L U lambda^{-1/4},
                # both D^{-1}xD^{-T} and D^T zD equal diag(sqrt(lambda)).
                l=(np.linalg.cholesky(x) if len(x)>32 else cholesky(x,lower=True,check_finite=False))
                if np.max(np.abs(l@l.T-x))>1e-9*(1+np.max(np.abs(x))):raise ArithmeticError("Cholesky residual")
                e,u=eigh(symmetric(l.T@z@l),check_finite=False)
                if e[0]<=0: raise ArithmeticError("lost SPD")
                v=np.sqrt(e)
                D=(l@u)/np.sqrt(v)
                Di=(np.sqrt(v)[:,None]*u.T)@solve_triangular(l,np.eye(len(l)),lower=True,check_finite=False)
                w=symmetric(Di.T@Di)
                ci.append(w);cs.append(D);Ls_inv.append(Di);ev.append(v)
                # Symmetric Kronecker products on upper-triangle coordinates.
                term=w[i[:,None],i]*w[j[:,None],j]+w[i[:,None],j]*w[j[:,None],i]
                parts.append((.5*m[:,None]*term*m).ravel())
            H=coo_matrix((np.concatenate(parts),(self.rows,self.cols)),shape=(n,n)).tocsc()
            K=bmat([[H,self.E.T],[self.E,None]],format='csc')
            # Symmetric diagonal scaling reduces the range near the optimal face.
            sd=1/np.sqrt(np.maximum(H.diagonal(),1e-100))
            ed=1/np.maximum(np.sqrt(self.E.power(2)@(sd**2)),1e-100)
            S=np.r_[sd,ed]
            K.data*=S[K.indices]*np.repeat(S,np.diff(K.indptr))
            lu=splu(K,permc_spec='COLAMD' if self.d<=48 else 'MMD_AT_PLUS_A')
            def direction(R):
                rhs=-self.cost.copy()
                for ix,z,r in zip(self.maps,Z,R):
                    np.add.at(rhs,ix.ravel(),(z+r).ravel())
                vec=np.r_[rhs,-self.E@self.x]
                sol=lu.solve(S*vec)*S
                dx=sol[:n]
                dxs=[dx[ix] for ix in self.maps]
                dz=[symmetric(r-w@a@w) for r,w,a in zip(R,ci,dxs)]
                return dx,dxs,dz
            # Evaluate eigenvalues of relative directions in scaled coordinates.
            def rel(xs,zs):
                ux=[symmetric(w@a@w.T) for w,a in zip(Ls_inv,xs)]
                uz=[symmetric(D.T@a@D) for D,a in zip(cs,zs)]
                def stepbound(bl):
                    lo=min(eigh(a/np.sqrt(np.outer(v,v)),eigvals_only=True,subset_by_index=(0,0),check_finite=False)[0] for a,v in zip(bl,ev))
                    return -1/lo if lo<0 else 1e20
                return ux,uz,stepbound(ux),stepbound(uz)
            dx,ax,az=direction([-z for z in Z])
            ux,uz,pa,da=rel(ax,az)
            pa=min(1.,pa);da=min(1.,da)
            a_mu=sum(np.einsum('ij,ij->',x+pa*a,z+da*b) for x,z,a,b in zip(X,Z,ax,az))/total
            sigma=max(0.,min(1.,a_mu/mu))**3
            R=[]
            for w,v,u,t,z in zip(Ls_inv,ev,ux,uz,Z):
                corr=(u@t+t@u)/(v[:,None]+v)
                R.append(symmetric(w.T@(np.diag(sigma*mu/v)-corr)@w)-z)
            dx,ax,az=direction(R)
            _,_,pa,da=rel(ax,az)
            if self.d>48 and min(pa,da)<.08:
                R=[symmetric(w.T@(np.diag(.35*mu/v))@w)-z for w,v,z in zip(Ls_inv,ev,Z)]
                dx,ax,az=direction(R)
                _,_,pa,da=rel(ax,az)
            frac=.985 if self.d<=48 else .97
            pa=min(1.,frac*pa);da=min(1.,frac*da)
            if min(pa,da)<1e-10: raise ArithmeticError("vanishing step")
            print(step,"C",self.x[0],"mu",mu,"steps",pa,da,"seconds",round(time.monotonic()-timer,2),flush=True)
            buf=np.concatenate([b.ravel() for b in X+Z]);buf.tofile(path)
            if mu*total<tol:return
            self.x+=pa*dx
            self.Z=[symmetric(z+da*a) for z,a in zip(Z,az)]
if __name__=='__main__':
    Problem(int(sys.argv[1])).solve(80,sys.argv[2],float(sys.argv[3]))
