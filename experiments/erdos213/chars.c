// For base d: every integer triangle (d,r,s), r,s<=d, squarefree part of H=(d+r+s)(-d+r+s)(d-r+s)(d+r-s); print counts per char <= LIM.
#include <stdio.h>
#include <stdlib.h>
int spf[300000];
int main(int argc,char**argv){ long long d=atoll(argv[1]); long long LIM=atoll(argv[2]); int M=3*d+5;
 for(int i=2;i<M;i++) if(!spf[i]) for(int j=i;j<M;j+=i) if(!spf[j]) spf[j]=i;
 static int pr[64]; static int ex[64];
 for(long long r=1;r<=d;r++) for(long long s=d-r+1;s<=d;s++){
   long long f[4]={d+r+s,-d+r+s,d-r+s,d+r-s}; int np=0;
   for(int k=0;k<4;k++){ long long v=f[k]; while(v>1){ int p=spf[v]; int e=0; while(v%p==0){v/=p;e++;} if(e&1){ int q; for(q=0;q<np;q++) if(pr[q]==p) break; if(q==np){pr[np]=p;ex[np]=0;np++;} ex[q]^=1; } } }
   long long c=1; int big=0; for(int q=0;q<np;q++) if(ex[q]){ c*=pr[q]; if(c>LIM){big=1;break;} }
   if(!big) printf("%lld %lld %lld\n",c,r,s);
 }
 return 0; }
