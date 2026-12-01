/* FIRST VERSION (produced run_85.log): reflection bound, no canonicity test.
   Maximum Sidon set in Z_n (sums a+b, a<=b, distinct mod n; equivalently all
   k(k-1) ordered differences distinct and nonzero).  See NOTES.md for the
   symmetry-breaking proof.  Usage: zn_sidon N1 N2  -> one line per n. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#define MAXN 512
#define W (MAXN/64)
#define MAXK 40
typedef struct { uint64_t w[W]; } bs;
static int n, target;
static int inv[MAXN];
static int canon=1;
static int S[MAXK], ns;
static unsigned char isD[MAXN];        /* difference set of current prefix */
static unsigned char unit[MAXN];
static int half[2*MAXN][2], nhalf[2*MAXN];
static long long nodes;
static int found[MAXK];
static int nounit; /* mode B: all differences must be non-units, only 0 fixed */

static inline void setb(bs *b, int i){ b->w[i>>6] |= 1ULL<<(i&63); }
static inline int getb(const bs *b, int i){ return (b->w[i>>6]>>(i&63))&1; }
static int gcd(int a,int b){ while(b){int t=a%b;a=b;b=t;} return a; }

/* count free candidates in (lo, hi] */
static int countfree(const bs *f, int lo, int hi){
  int c=0; for(int y=lo+1;y<=hi;y++) if(!getb(f,y)) c++; return c;
}

/* add x to prefix; f = forbidden set for the prefix before x; produce g */
static void addx(int x, const bs *f, bs *g){
  *g = *f;
  /* new differences */
  int nd[2*MAXK], m=0;
  for(int i=0;i<ns;i++){ int d=(x-S[i]+n)%n; nd[m++]=d; nd[m++]=(n-d)%n; }
  /* old diffs translated by x */
  for(int d=1; d<n; d++) if(isD[d]) setb(g,(x+d)%n);
  S[ns]=x;
  for(int j=0;j<m;j++) for(int i=0;i<=ns;i++) setb(g,(S[i]+nd[j])%n);
  for(int i=0;i<=ns;i++){ int s=(x+S[i])%n; for(int h=0;h<nhalf[s];h++) setb(g,half[s][h]); }
  for(int j=0;j<m;j++) isD[nd[j]]=1;
  ns++;
}
static void remx(void){
  ns--; int x=S[ns];
  for(int i=0;i<ns;i++){ int d=(x-S[i]+n)%n; isD[d]=0; isD[(n-d)%n]=0; }
}

/* Return 1 if some normalized image of the prefix is lexicographically
   smaller than the prefix (so the prefix cannot start a canonical set). */
static int notcanon(void){
  int K[MAXK];
  for(int ia=0;ia<ns;ia++) for(int ib=0;ib<ns;ib++){
    if(ia==ib) continue;
    int u=(S[ia]-S[ib]+n)%n; if(!unit[u]) continue;
    int ui=inv[u];
    for(int c=0;c<ns;c++) K[c]=(int)(((long)ui*((S[c]-S[ib]+n)%n))%n);
    /* insertion sort */
    for(int i=1;i<ns;i++){int v=K[i],j=i-1;while(j>=0&&K[j]>v){K[j+1]=K[j];j--;}K[j+1]=v;}
    for(int i=0;i<ns;i++){ if(K[i]<S[i]) return 1; if(K[i]>S[i]) break; }
  }
  return 0;
}
static int dfs(const bs *f, int last, int lim){
  nodes++;
  if(ns==target){ memcpy(found,S,sizeof(int)*ns); return 1; }
  int need=target-ns;
  if(countfree(f,last,lim)<need) return 0;
  for(int y=last+1;y<=lim;y++){
    if(getb(f,y)) continue;
    if(nounit){ int ok=1; for(int i=0;i<ns;i++) if(unit[(y-S[i]+n)%n]){ok=0;break;} if(!ok) continue; }
    bs g; addx(y,f,&g);
    int nl=lim;
    if(!nounit && ns==3){ int r=n+1-y; if(r<nl) nl=r; } /* reflection: max <= n+1-x2 */
    int r=dfs(&g,y,nl);
    remx();
    if(r) return 1;
    if(countfree(f,y,lim)<need) return 0;
  }
  return 0;
}

static int exists(int k, int mode_nounit){
  bs f; memset(&f,0,sizeof f); memset(isD,0,sizeof isD); ns=0; target=k; nounit=mode_nounit;
  /* mark residues >= n never used: loop bounds handle it */
  bs g; addx(0,&f,&g);
  if(k<=1){ memcpy(found,S,sizeof(int)*ns); return 1; }
  if(!nounit){ bs h; addx(1,&g,&h); if(k==2){memcpy(found,S,sizeof(int)*2);return 1;} return dfs(&h,1,n-1); }
  return dfs(&g,0,n-1);
}

int main(int argc,char**argv){
  int n1=atoi(argv[1]), n2=atoi(argv[2]); if(argc>3) canon=atoi(argv[3]);
  for(n=n1;n<=n2;n++){
    for(int i=1;i<n;i++){inv[i]=0; for(int j=1;j<n;j++) if((long)i*j%n==1){inv[i]=j;break;}}
    int phi=0; for(int i=0;i<n;i++){ unit[i]=(gcd(i,n)==1); phi+=unit[i]; }
    memset(nhalf,0,sizeof nhalf);
    for(int y=0;y<n;y++){ int s=(2*y)%n; half[s][nhalf[s]++]=y; }
    int U=1; while((U+1)*U<=n-1) U++;
    clock_t t0=clock(); long long totnodes=0;
    int best=-1; int wit[MAXK]; char proof[256]="";
    for(int k=U;k>=2;k--){
      int need_b = (k*(k-1) <= n-1-(phi-1)-0) ; /* nonzero non-units = n-phi (0 excluded is a nonunit when n>1) */
      /* nonzero nonunits count = n - phi - 1 ; if k(k-1) > that, a unit difference exists */
      need_b = (k*(k-1) <= n-phi-1);
      nodes=0; int r=exists(k,0); totnodes+=nodes;
      if(!r && need_b){ nodes=0; r=exists(k,1); totnodes+=nodes; }
      if(r){ best=k; memcpy(wit,found,sizeof(int)*k); break; }
      char tmp[64]; sprintf(tmp," k=%d:none(nodes=%lld%s)",k,nodes,need_b?",B":""); strcat(proof,tmp);
    }
    printf("%d %d [",n,best);
    for(int i=0;i<best;i++) printf(i?",%d":"%d",wit[i]);
    printf("] U=%d%s total_nodes=%lld time=%.2fs\n",U,proof,totnodes,(double)(clock()-t0)/CLOCKS_PER_SEC);
    fflush(stdout);
  }
}
