// For primes p in [P0, P1], j in [1, J]: m = j*p^2. Find the maximal run [a, b] of consecutive
// integers containing m, all p-smooth (every prime factor <= p). Print windows with b - a >= MINLEN.
// Computation only (search for witnesses of Erdos #382 parts.ii); Lean re-checks any witness used.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 mulmod(u64 a, u64 b, u64 m){ return (u64)((u128)a*b % m); }
static u64 powmod(u64 a, u64 e, u64 m){ u64 r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1;} return r; }
static int is_prime(u64 n){
  if(n<2) return 0;
  static const u64 sp[12]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){ if(n%sp[i]==0) return n==sp[i]; }
  u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){ u64 x=powmod(sp[i],d,n); if(x==1||x==n-1) continue; int ok=0;
    for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){ok=1;break;} } if(!ok) return 0; }
  return 1;
}
static u64 gcd(u64 a,u64 b){ while(b){u64 t=a%b;a=b;b=t;} return a; }
static u64 rho(u64 n){ // n odd composite, no tiny factors
  for(u64 c=1;;c++){
    u64 y=2,x,g=1,q=1,ys=2; u64 r=1,m=128;
    do{ x=y; for(u64 i=0;i<r;i++) y=(mulmod(y,y,n)+c)%n;
      u64 k=0;
      do{ ys=y; u64 lim = (m < r-k)? m : r-k;
        for(u64 i=0;i<lim;i++){ y=(mulmod(y,y,n)+c)%n; q=mulmod(q, x>y? x-y : y-x, n);} 
        g=gcd(q,n); k+=m; } while(k<r && g==1);
      r<<=1; } while(g==1);
    if(g==n){ do{ ys=(mulmod(ys,ys,n)+c)%n; g=gcd(x>ys? x-ys: ys-x, n);} while(g==1); }
    if(g!=n) return g;
  }
}
static int smallp[200]; static int nsmall=0;
static int big_ok(u64 n, u64 B){ // all prime factors of n (no factor < 1000) are <= B
  if(n<=B) return 1;
  if(is_prime(n)) return 0;
  u64 d=rho(n); return big_ok(d,B) && big_ok(n/d,B);
}
static int smooth(u64 n, u64 B){
  for(int i=0;i<nsmall;i++){ u64 q=smallp[i]; while(n%q==0) n/=q; }
  return big_ok(n,B);
}
int main(int argc,char**argv){
  if(argc<5){ fprintf(stderr,"usage: ps P0 P1 J MINLEN\n"); return 2; }
  u64 P0=strtoull(argv[1],0,10), P1=strtoull(argv[2],0,10); int J=atoi(argv[3]); int MINLEN=atoi(argv[4]);
  for(int q=2;q<1000;q++){ int pr=1; for(int d=2;d*d<=q;d++) if(q%d==0){pr=0;break;} if(pr) smallp[nsmall++]=q; }
  // segmented sieve over [P0, P1]
  u64 SEG=1<<22; u64 r=1; while(r*r<=P1) r++;
  char *base=calloc(r+1,1); for(u64 i=2;i<=r;i++) if(!base[i]) for(u64 k=i*i;k<=r;k+=i) base[k]=1;
  char *seg=malloc(SEG); u64 nprimes=0;
  for(u64 lo=P0; lo<=P1; lo+=SEG){
    u64 hi=lo+SEG-1; if(hi>P1) hi=P1; memset(seg,0,hi-lo+1);
    for(u64 i=2;i<=r;i++) if(!base[i]){ u64 s=(lo+i-1)/i*i; if(s<i*i) s=i*i; for(u64 k=s;k<=hi;k+=i) seg[k-lo]=1; }
    for(u64 p=lo;p<=hi;p++){ if(p<2||seg[p-lo]) continue; nprimes++;
      for(int j=1;j<=J;j++){ u64 m=(u64)j*p*p;
        // j must be p-smooth: true since j <= J < p
        u64 a=m, b=m;
        while(smooth(a-1,p)) a--;
        // early cut: need b - a >= MINLEN
        while(smooth(b+1,p)) b++;
        if((int)(b-a)>=MINLEN) { printf("p=%llu j=%d m=%llu u=%llu v=%llu len=%llu\n",(unsigned long long)p,j,(unsigned long long)m,(unsigned long long)a,(unsigned long long)b,(unsigned long long)(b-a)); fflush(stdout);} }
    }
  }
  fprintf(stderr,"done P0=%llu P1=%llu primes=%llu\n",(unsigned long long)P0,(unsigned long long)P1,(unsigned long long)nprimes);
  return 0;
}
