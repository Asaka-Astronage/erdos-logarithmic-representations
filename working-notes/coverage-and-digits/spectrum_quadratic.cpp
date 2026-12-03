// Evaluate every nonhorizontal character using a length-p Bluestein transform per vertical frequency.
#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <vector>
using C=std::complex<double>;
constexpr double pi=3.14159265358979323846;
C phase(double x){return std::polar(1.,2*pi*x);}
void fft(std::vector<C>&v,bool inv){
    int n=v.size();for(int i=1,j=0;i<n;++i){int k=n>>1;for(;j&k;k>>=1)j^=k;j^=k;if(i<j)std::swap(v[i],v[j]);}
    for(int len=2;len<=n;len*=2){C s=phase((inv?-1.:1.)/len);
        for(int i=0;i<n;i+=len){C z=1.;for(int k=0;k<len/2;++k){C a=v[i+k],b=z*v[i+k+len/2];v[i+k]=a+b;v[i+k+len/2]=a-b;z*=s;}}}
    if(inv)for(C &a:v)a/=n;
}
int main(int argc,char**argv){
    if(argc!=3)return 1;int p=std::atoi(argv[1]),curv=std::atoi(argv[2]);if(p<3||p>9000)return 1;
    int N=1;while(N<2*p)N*=2;std::vector<C> z(p),ker(N),e(p),v(N),raw(p),step(p);
    for(int x=0;x<p;++x){z[x]=phase((long long)x*x%(2*p)/(2.*p));e[x]=phase(x/double(p));step[x]=phase(x/(double(p)*p));}
    ker[0]=1.;for(int x=1;x<p;++x)ker[x]=ker[N-x]=std::conj(z[x]);fft(ker,false);
    std::vector<double> cut={.5,.25,.125,.0625,.03125,.015625,.0078125,.00390625,.001};
    std::vector<long long> sm(cut.size());double minval=10,maxval=0,err=0,directerr=0;int argm=0,argh=0;
    for(int m=1;m<p;++m){
        std::fill(v.begin(),v.end(),0.);C multiplier=phase(m/(double(p)*p)),power=1.;
        for(int x=0;x<p;++x){int y=(long long)x*x%p*curv%p;
            raw[x]=e[(long long)m*y%p]*power;power*=multiplier;v[x]=raw[x]*z[x];}
        fft(v,false);for(int j=0;j<N;++j)v[j]*=ker[j];fft(v,true);
        double E=0;for(int h=0;h<p;++h){v[h]*=z[h];double mag=std::abs(v[h])/std::sqrt(p);E+=mag*mag;
            if(mag<minval){minval=mag;argm=m;argh=h;}maxval=std::max(maxval,mag);
            for(size_t j=0;j<cut.size();++j)if(mag<cut[j])++sm[j];
            if((p<=43||m%257==0)&&(h==0||h==m)){C chk=0.;for(int x=0;x<p;++x)chk+=raw[x]*e[(long long)h*x%p];directerr=std::max(directerr,std::abs(chk-v[h])/std::sqrt(p));}}
        err=std::max(err,std::abs(E-p)/p);
    }
    if(err>1e-8||directerr>1e-8)return 2;std::cout<<std::setprecision(10)<<"{\"p\":"<<p<<",\"curvature\":"<<curv<<",\"nonhorizontal\":"<<1LL*p*(p-1)<<",\"min_scaled\":"<<minval<<",\"max_scaled\":"<<maxval<<",\"argmin\":["<<argm<<","<<argh<<"],\"below\":[";
    for(size_t i=0;i<cut.size();++i)std::cout<<(i?",":"")<<"["<<cut[i]<<","<<sm[i]<<"]";
    std::cout<<"],\"max_relative_parseval_error\":"<<err<<",\"direct_error\":"<<directerr<<"}"<<std::endl;
}
