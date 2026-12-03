// A finite pair of the prescribed-power construction. Each row check certifies all low residues.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
#include <vector>
using Z = int;
constexpr Z M=5, T=1<<20;
Z ceildiv(Z a,Z b){return (a+b-1)/b;}
struct Slice {
    Z lo, hi;
    std::vector<unsigned char> color;
    Slice(Z y, Z a, Z b, Z shift): lo(ceildiv(a*y-100*shift,100*M)),
        hi((b*y-100*shift)/(100*M)-1), color(hi+1,0) {}
};
void insist(bool ok){if(!ok) throw std::runtime_error("finite certificate failed");}
struct Result {Z self,skip,unique,main_points,aux_points,holes_after_pivot;};
Result verify(Z y, Z shift, Z u, Z v, std::uint32_t seed, bool positive){
    Slice main(y,28,76,shift), aux(y/16,80,83,shift);
    const Z h0=u+v;std::mt19937 rng(seed);
    // Same-color assignment at reflected occupied rows. Occupancy itself stays independent of reflection.
    for(Z i=main.lo+int(rng()%2);i<=main.hi;i+=2+int(rng()%2)) main.color[i]=1+rng()%2;
    for(Z i=main.lo;i<=main.hi;i++){
        const Z j=h0-i;
        if(j>i && j<=main.hi && main.color[i] && main.color[j]) main.color[j]=main.color[i];
    }
    for(Z a: {u,v}) for(Z i=a-1;i<=a+1;i++) main.color[i]=0;
    main.color[u]=1; main.color[v]=2;
    // Both reflected mates of the overwritten rows belong to the same reserved pair.
    for(Z i=aux.lo;i<=aux.hi;i++) if(!(i&1)) aux.color[i]=3;
    const std::array<Z,3> base = positive ? std::array<Z,3>{4,1,2} : std::array<Z,3>{1,4,3};
    std::set<Z> cyclic,ordinary;
    for(Z a:base)for(Z b:base){cyclic.insert((a+b)%M);ordinary.insert(a+b);}
    insist(cyclic.size()==M && ordinary.size()==6);
    Z lo=ceildiv(58*y,100), hi=150*y/100;
    Z hmin=(lo-2*shift-2*(M-1))/M, hmax=(hi-2*shift)/M;
    Z private_count=0;
    for(Z h=hmin;h<=hmax;h++){
        int seen=0;
        Z l=std::max(main.lo,h-main.hi), r=std::min(main.hi,h-main.lo);
        for(Z i=l;i<=r && (seen!=7 || h==h0);i++){
            int a=main.color[i],b=main.color[h-i];
            if(!a||!b)continue;
            seen|=(1<<(a+b-2));
            if(h==h0 && a==1 && b==2){insist(i==u && h-i==v);private_count++;}
        }
        insist(seen==7);
    }
    insist(private_count==1);
    const Z self=hi-lo+1;
    lo=ceildiv(35*y,100);hi=60*y/100;
    hmin=(lo-2*shift-2*(M-1))/M;hmax=(hi-2*shift)/M;
    // Check that every required row-sum has the needed main color opposite an even auxiliary row.
    std::array<std::array<Z,2>,2> last{};
    for(auto &a:last)a.fill(-1);
    Z tip=main.lo-1;
    for(Z h=hmin;h<=hmax;h++){
        Z l=std::max(main.lo,h-aux.hi),r=std::min(main.hi,h-aux.lo);
        for(;tip<r;){++tip;if(main.color[tip])last[main.color[tip]-1][tip&1]=tip;}
        for(Z c:{0,1}){
            Z i=last[c][h&1];insist(i>=l && i<=r && aux.color[h-i]);
        }
    }
    Z points=0,auxpoints=0;
    for(Z i=main.lo;i<=main.hi;i++)if(main.color[i]){
        insist(!main.color[i-1]); points+=main.color[i]==1?1:2;
    }
    for(Z i=aux.lo;i<=aux.hi;i++)if(aux.color[i]){insist(!aux.color[i-1]);auxpoints+=3;}
    const Z skip=hi-lo+1;
    // Delete only the central-color point of the reserved row. Count all ordinary
    // missing targets in the entire protected band; every other stage is excluded by its support.
    main.color[u]=0;
    lo=ceildiv(104*y,100);hi=ceildiv(106*y,100)-1;
    hmin=(lo-2*shift-2*(M-1))/M;hmax=(hi-2*shift)/M;
    std::vector<unsigned char> available(hmax-hmin+1,0);
    for(Z h=hmin;h<=hmax;h++){
        int seen=0;
        Z l=std::max(main.lo,h-main.hi),r=std::min(main.hi,h-main.lo);
        for(Z i=l;i<=r&&seen!=7;i++){
            int a=main.color[i],b=main.color[h-i];if(a&&b)seen|=1<<(a+b-2);
        }available[h-hmin]=seen;
    }
    Z holes=0;
    for(Z n=lo;n<=hi;n++){
        bool alive=false;
        for(int i=0;i<3;i++)for(int j=i;j<3;j++){
            Z top=n-2*shift-base[i]-base[j];if(top%M)continue;
            int category=(i!=0)+(j!=0);
            if(available[top/M-hmin]&(1<<category))alive=true;
        }
        holes+=!alive;
    }
    insist(holes>=2);
    return {self,skip,private_count,points,auxpoints,holes};
}
int main(){
    Z shift=(2*T)%M, u=(45*T)/(100*M),v=(60*T)/(100*M);
    Z up=(2*T-shift)/M-1-u,vp=(420*T)/(100*M)-up;
    for(bool pos:{true,false}){
        Z y=pos?T:4*T;
        Result r=verify(y,pos?0:shift,pos?u:up,pos?v:vp,pos?128781:715677,pos);
        std::cout<<"Y, self covered ordinary targets, skip covered ordinary targets, designated row pair, occupied points main/aux "
                 <<y<<' '<<r.self<<' '<<r.skip<<' '<<r.unique<<' '<<r.main_points<<' '<<r.aux_points<<'\n';
        std::cout<<"ordinary holes in the entire protected interval after one anchor-point deletion "<<r.holes_after_pivot<<'\n';
    }
    for(Z b:{1,2}){
        Z left=M*u+4, right=shift+M*up+1;
        Z nplus=left+M*v+b, nminus=right+shift+M*vp+(M-b);
        insist(left+right==2*T && 104*T<=100*nplus && 100*nplus<106*T);
        insist(416*T<=100*nminus && 100*nminus<424*T);
        std::cout<<"private target pair and fixed ordinary sum "<<nplus<<' '<<nminus<<' '<<left+right<<'\n';
    }
}
