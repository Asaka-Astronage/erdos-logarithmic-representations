#include <stdio.h>
#include <stdlib.h>
int R,P; int x[400]; int r[800]; long long cnt;
void dfs(int i){ // decide x[i]; after deciding x[i], r(i) is final (sums of elements <= i)
  if(i>P){cnt++;return;}
  for(int b=1;b>=0;b--){
    x[i]=b; int ok=1;
    if(b){ for(int j=0;j<i;j++) if(x[j]) r[i+j]+=2; r[2*i]+=1; }
    if(r[i]<1) ok=0;
    for(int n=i;n<=2*i && ok;n++) if(n<=P && r[n]>R) ok=0; // upper bound only checked within [0,P]
    if(ok) dfs(i+1);
    if(b){ for(int j=0;j<i;j++) if(x[j]) r[i+j]-=2; r[2*i]-=1; }
  }
  x[i]=0;
}
int main(int c,char**v){R=atoi(v[1]);P=atoi(v[2]);x[0]=1;r[0]=1;dfs(1);printf("R=%d P=%d prefixes=%lld\n",R,P,cnt);}
