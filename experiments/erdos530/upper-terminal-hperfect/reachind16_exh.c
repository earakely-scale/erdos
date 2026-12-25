/* REACHIND16 (t-ea24ee926d): exhaustive max C*(Theorem 4) over all k-sets of labels, via the signed-residual form
   C(v) = 2 D(v) (reachind16.C_phi); a label is its nonzero phi value in [-148,148] (T d -> d, R s -> -s), beta = 149.
   Build: gcc -O2 -o exh reachind16_exh.c;  run: ./exh k  (k = 2, 3: seconds; k = 4: about 5 min) */
#include <stdio.h>
#include <stdlib.h>
#define B 149
#define OFF 148
static int k, S[8], in[297]; static long best=-1; static int bestS[8]; static long hist[4096];
static long D(int fv){ long n=0; int vals[9]; int nv=0; for(int i=0;i<k;i++) vals[nv++]=S[i]; vals[nv++]=0;
  for(int a=0;a<nv;a++){int x=vals[a]; long wx=(x==0)?k:1;
   for(int b=0;b<nv;b++){int y1=vals[b]; long w1=(y1==0)?k:1;
    for(int e=-1;e<=1;e+=2){int y2=fv+x-y1-e*B; if(y2<-148||y2>148) continue;
      long w2; if(y2==0) w2=k; else if(in[y2+OFF]) w2=1; else continue;
      if(((fv<0)+(x<0))!=((y1<0)+(y2<0))) continue;
      n+=wx*w1*w2;}}}
  return n;}
static void rec(int i,int start){ if(i==k){ long m=D(0); for(int j=0;j<k;j++){long d=D(S[j]); if(d>m)m=d;}
   long c=2*m; if(c<4096)hist[c]++; if(c>best){best=c; for(int j=0;j<k;j++)bestS[j]=S[j];} return;}
 for(int v=start;v<=148;v++){ if(v==0) continue; S[i]=v; in[v+OFF]=1; rec(i+1,v+1); in[v+OFF]=0; }}
int main(int c,char**a){ k=atoi(a[1]); rec(0,-148); printf("k=%d max C*=%ld at phi set",k,best); for(int j=0;j<k;j++)printf(" %d",bestS[j]);
 printf("\nhistogram C*:count"); for(int i=0;i<4096;i++) if(hist[i]) printf(" %d:%ld",i,hist[i]); printf("\n"); return 0;}
