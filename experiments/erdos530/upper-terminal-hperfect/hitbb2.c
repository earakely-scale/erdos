/* hitbb with mask-major bitsets (same I/O and search tree up to the choice of branching mask:
   the branching mask is the unhit mask with fewest allowed sites among the first CAND unhit masks). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned __int128 u128;
#define CAND 64
static int m,W; static u128 *M; static uint64_t *cov; static long long nodes; static int chosen[130];
static int pc(u128 x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
static int ctz(u128 x){uint64_t lo=(uint64_t)x; return lo?__builtin_ctzll(lo):64+__builtin_ctzll((uint64_t)(x>>64));}
static int rec(uint64_t *un,u128 forb,int depth,int nch){
  nodes++;
  int any=0; for(int w=0;w<W;w++) if(un[w]){any=1;break;}
  if(!any) return nch;
  if(depth==0) return -1;
  u128 allow=~forb; int best=-1,bc=1<<30,seen=0;
  if(depth==1){u128 a=allow; for(int w=0;w<W;w++){uint64_t x=un[w]; while(x){int i=w*64+__builtin_ctzll(x); x&=x-1; a&=M[i]; if(!a) return -1;}} chosen[nch]=ctz(a); return nch+1;}
  u128 used=0; int cnt=0;
  for(int w=0;w<W;w++){uint64_t x=un[w]; while(x){int i=w*64+__builtin_ctzll(x); x&=x-1; u128 y=M[i]&allow;
      if(!y) return -1;
      if(seen<CAND){int c=pc(y); if(c<bc){bc=c;best=i;} seen++;}
      if(!(y&used)){used|=y; if(++cnt>depth) return -1;}}}
  u128 c=M[best]&allow; u128 f=forb;
  uint64_t *nun=malloc(8*W);
  while(c){int v=ctz(c); u128 b=((u128)1)<<v; c^=b;
    uint64_t *cv=cov+(size_t)v*W; for(int w=0;w<W;w++) nun[w]=un[w]&~cv[w];
    chosen[nch]=v;
    int r=rec(nun,f,depth-1,nch+1);
    if(r>=0){free(nun);return r;}
    f|=b;}
  free(nun); return -1;
}
int main(void){
  int s,req; unsigned long long fh,fl;
  if(scanf("%d %llx %llx %d %d",&s,&fh,&fl,&req,&m)!=5) return 2;
  M=malloc(sizeof(u128)*m); W=(m+63)/64;
  for(int i=0;i<m;i++){unsigned long long h,l; if(scanf("%llx %llx",&h,&l)!=2) return 2; M[i]=((u128)h<<64)|l;}
  cov=calloc((size_t)128*W,8);
  for(int i=0;i<m;i++) for(int v=0;v<128;v++) if((M[i]>>v)&1) cov[(size_t)v*W+i/64]|=1ULL<<(i%64);
  u128 forb=((u128)fh<<64)|fl; uint64_t *un=calloc(W,8); int nch=0;
  for(int i=0;i<m;i++) un[i/64]|=1ULL<<(i%64);
  if(req>=0){u128 b=((u128)1)<<req; if(forb&b){printf("NONE\n0\n");return 0;} chosen[nch++]=req; s--;
    for(int w=0;w<W;w++) un[w]&=~cov[(size_t)req*W+w];}
  int r = s<0 ? -1 : rec(un,forb,s,nch);
  if(r<0){printf("NONE\n%lld\n",nodes);return 0;}
  u128 T=0; for(int i=0;i<r;i++) T|=((u128)1)<<chosen[i];
  for(int i=0;i<m;i++) if(!(M[i]&T)){printf("BUG\n");return 3;}
  if(T&forb){printf("BUG\n");return 3;}
  printf("HIT"); for(int i=0;i<r;i++) printf(" %d",chosen[i]); printf("\n%lld\n",nodes);
  return 0;
}
