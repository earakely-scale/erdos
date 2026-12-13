// Erdős #105, gap |A| - |B| = NA - NB: exhaustive search for a finite non-collinear set A of NA points
// in the projective plane, drawn from a fixed pool, such that the lines spanned by A can be met by NB points
// outside A (every line through two points of A contains a point of B, B ∩ A = ∅). B is not restricted to the
// pool: the cover check uses every intersection point of two lines of A (also at infinity), and a B point
// on only one line is always available.
// Pool: mode 0 = N×M grid (z = 1) plus the primitive directions (dx, dy, 0) with |dx|, |dy| <= D;
//       mode 1 = all projective points (x, y, z), gcd 1, with max(|x|, |y|, |z|) <= H.
// Prunes, each a necessary condition for every subset S of a valid A:
//  (i)   lines(S) <= NB * floor(|S| / 2)  (the lines through one B point are disjoint on A);
//  (ii)  lines of S through any p in S <= NB  (they pairwise meet only at p ∈ A, so each needs its own B point);
//  (iii) exact cover check (at most NB points) from |S| >= 7 and at |S| = NA;
//  (iv)  mode 1 only (unless NOSYM is set): keep S only if it is lex-minimal under the 24 signed coordinate
//        permutations, which map the pool to itself and preserve collinearity;
//  (v)   mode 0 only: the first (smallest-index) point of A is a direction or lies in column x = 0. A set with
//        no direction can be translated in x so that it meets column x = 0, staying in the grid.
// Usage: search 0 NA NB maxfound N D [M]   |   search 1 NA NB maxfound H
// Env: W=k WID=i runs share i of k of the depth-4 prefixes; NOSYM=1 turns off (iv).
// Output: one "FOUND:" line per solution (homogeneous coordinates) on stdout; progress and totals on stderr.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef long long ll;
int NA, NB; int W=1, WID=0, SPLITD=4; long long splitctr=0; ll PX[2000],PY[2000],PZ[2000]; int NP; int sel[32]; long long nodes=0,found=0; int firstmax; long long maxfound;
static int colin(int i,int j,int k){
  ll d = PX[i]*(PY[j]*PZ[k]-PZ[j]*PY[k]) - PY[i]*(PX[j]*PZ[k]-PZ[j]*PX[k]) + PZ[i]*(PX[j]*PY[k]-PY[j]*PX[k]);
  return d==0; }
int nl; unsigned lm[256]; ll la[256], lb[256], lc[256];
static int lines(int m){
  nl=0;
  for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
    unsigned bit=(1u<<i)|(1u<<j); int dup=0;
    for(int t=0;t<nl;t++) if((lm[t]&bit)==bit){dup=1;break;}
    if(dup) continue;
    unsigned mask=bit;
    for(int k=0;k<m;k++) if(k!=i&&k!=j&&colin(sel[i],sel[j],sel[k])) mask|=1u<<k;
    int a=sel[i], b=sel[j];
    la[nl]=PY[a]*PZ[b]-PZ[a]*PY[b]; lb[nl]=PZ[a]*PX[b]-PX[a]*PZ[b]; lc[nl]=PX[a]*PY[b]-PY[a]*PX[b];
    lm[nl++]=mask;
    if(nl>64) return 0;
  }
  return 1;
}
static int degok(int m){
  for(int i=0;i<m;i++){int d=0; for(int t=0;t<nl;t++) if(lm[t]>>i&1) d++; if(d>NB) return 0;}
  return 1;
}
uint64_t cand[8192]; int nc;
int NG=0; int gimg[48][2000]; int Hh=0; int idx3[41][41][41];
static int lookup(ll x,ll y,ll z){ ll f = x? x : (y? y : z); if(f<0){x=-x;y=-y;z=-z;} return idx3[x+Hh][y+Hh][z+Hh]; }
static void buildG(void){
  int perms[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
  for(int pi=0;pi<6;pi++)for(int sg=0;sg<8;sg++){
    if(pi==0&&sg==0) continue; // identity
    for(int i=0;i<NP;i++){ ll v[3]={PX[i],PY[i],PZ[i]}; ll w[3];
      for(int c=0;c<3;c++){ w[c]=v[perms[pi][c]]*((sg>>c&1)?-1:1); }
      gimg[NG][i]=lookup(w[0],w[1],w[2]); }
    NG++; }
}
static int icmp(const void*a,const void*b){return *(int*)a-*(int*)b;}
static int canon_ok(int m){
  int t[32];
  for(int g=0;g<NG;g++){ for(int i=0;i<m;i++) t[i]=gimg[g][sel[i]]; qsort(t,m,sizeof(int),icmp);
    for(int i=0;i<m;i++){ if(t[i]<sel[i]) return 0; if(t[i]>sel[i]) break; } }
  return 1; }
static int cover(uint64_t unc,int budget,int maxpop){
  if(!unc) return 1;
  if(budget==0) return 0;
  if(__builtin_popcountll(unc) > budget*maxpop) return 0;
  int L=__builtin_ctzll(unc);
  for(int c=0;c<nc;c++) if(cand[c]>>L&1){ if(cover(unc&~cand[c],budget-1,maxpop)) return 1; }
  return cover(unc&~(1ull<<L),budget-1,maxpop);
}
static int coverable(void){
  nc=0;
  for(int s=0;s<nl;s++)for(int t=s+1;t<nl;t++){
    if(lm[s]&lm[t]) continue;
    ll X=lb[s]*lc[t]-lb[t]*lc[s], Y=lc[s]*la[t]-lc[t]*la[s], Z=la[s]*lb[t]-la[t]*lb[s];
    uint64_t mk=0;
    for(int u=0;u<nl;u++) if(la[u]*X+lb[u]*Y+lc[u]*Z==0) mk|=1ull<<u;
    if(__builtin_popcountll(mk)<2) continue;
    int dup=0; for(int c=0;c<nc;c++) if(cand[c]==mk){dup=1;break;}
    if(!dup && nc<8192) cand[nc++]=mk;
  }
  for(int i=0;i<nc;i++)for(int j=i+1;j<nc;j++) if(__builtin_popcountll(cand[j])>__builtin_popcountll(cand[i])){uint64_t t=cand[i];cand[i]=cand[j];cand[j]=t;}
  int maxpop=nc?__builtin_popcountll(cand[0]):1;
  uint64_t all=(nl==64)?~0ull:((1ull<<nl)-1);
  return cover(all,NB,maxpop);
}
static void dfs(int m,int start){
  nodes++;
  if(m==SPLITD){ if((splitctr++ % W)!=WID) return; }
  if(m==2){ fprintf(stderr,"prog %d %d nodes %lld found %lld\n",sel[0],sel[1],nodes,found); }
  if(m>=1 && NG && !canon_ok(m)) return;
  if(m>=3){ if(!lines(m)) return; if(nl > NB*(m/2)) return; if(!degok(m)) return;
    if((m>=7||m==NA) && !coverable()) return;
    if(m==NA){ if(nl==1) return; found++; printf("FOUND:"); for(int i=0;i<NA;i++) printf(" (%lld,%lld,%lld)",PX[sel[i]],PY[sel[i]],PZ[sel[i]]); printf("\n"); fflush(stdout);
      if(found>=maxfound){fprintf(stderr,"nodes %lld found %lld (stopped)\n",nodes,found); exit(0);} return; } }
  for(int p=start;p<NP;p++){ if(m==0 && p>=firstmax) break; if(NP-p < NA-m) break; sel[m]=p; dfs(m+1,p+1); }
}
static int gcd3(ll a,ll b,ll c){ a=llabs(a);b=llabs(b);c=llabs(c); while(b){ll t=a%b;a=b;b=t;} while(c){ll t=a%c;a=c;c=t;} return (int)a; }
int main(int argc,char**argv){
  if(argc<6){ fprintf(stderr,"usage: search 0 NA NB maxfound N D [M] | search 1 NA NB maxfound H\n"); return 1; }
  int mode=atoi(argv[1]); NA=atoi(argv[2]); NB=atoi(argv[3]); maxfound=atoll(argv[4]);
  if(mode==0){ int N=atoi(argv[5]), D=atoi(argv[6]); int M=argc>7?atoi(argv[7]):N;
    for(int dx=0;dx<=D;dx++)for(int dy=-D;dy<=D;dy++){
      if(dx==0&&dy<=0) continue;
      if(gcd3(dx,dy,0)!=1) continue;
      PX[NP]=dx;PY[NP]=dy;PZ[NP]=0;NP++; }
    int nd=NP; for(int x=0;x<N;x++)for(int y=0;y<M;y++){PX[NP]=x;PY[NP]=y;PZ[NP]=1;NP++;}
    firstmax=nd+M;
  } else { int H=atoi(argv[5]);
    // order: low height first
    for(int h=1;h<=H;h++)
    for(ll x=-H;x<=H;x++)for(ll y=-H;y<=H;y++)for(ll z=-H;z<=H;z++){
      ll mx=llabs(x); if(llabs(y)>mx)mx=llabs(y); if(llabs(z)>mx)mx=llabs(z); if(mx!=h) continue;
      if(gcd3(x,y,z)!=1) continue;
      // canonical sign: first nonzero coordinate positive
      ll f = x? x : (y? y : z); if(f<0) continue;
      PX[NP]=x;PY[NP]=y;PZ[NP]=z; idx3[x+H][y+H][z+H]=NP; NP++; }
    firstmax=NP; Hh=H; if(!getenv("NOSYM")) buildG();
  }
  if(NA>32 || NB*(NA/2)>64){ fprintf(stderr,"unsupported: needs NA <= 32 and NB*floor(NA/2) <= 64\n"); return 1; }
  if(getenv("W")){W=atoi(getenv("W"));WID=atoi(getenv("WID"));}
  fprintf(stderr,"pool %d W %d WID %d\n",NP,W,WID);
  dfs(0,0);
  fprintf(stderr,"nodes %lld found %lld\n",nodes,found);
}
