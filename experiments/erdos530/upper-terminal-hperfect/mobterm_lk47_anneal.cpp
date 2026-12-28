// MOBTERM_LK47 development tool: simulated annealing for a cap-5 edge set S (k = 11 Möbius core, T4 = 1600).
// NOT part of the check.  mobterm_lk47.py recounts its results exactly and runs no search.
//
// Compile:  g++ -O3 -march=native -std=c++17 -pthread mobterm_lk47_anneal.cpp -o anneal
// Input:    hdr.bin inv.bin pairs.bin row.bin deg.bin sites.bin in the current folder, written by
//           python3 -IB mobterm_lk47_dump.py OUTDIR  (LK15's pool and LK19's rows).
// Run:      ./anneal SECONDS START  TSTART UP MIX INC  [TSTART UP MIX INC ...]     (four numbers per thread)
//   START   file of "a b" lines to start from, or - for the built-in greedy
//   TSTART  start temperature, in 1/100 of excess; cooled geometrically to TE = 50 over SECONDS
//   UP      proposals between two row-weight updates
//   MIX     percentage of proposals aimed at a loaded row
//   INC     weight added to each loaded row at an update (weights decay by 1/20 towards 100); 0 = fixed weights
// Output:  best.txt (best state, unsorted) and end<thread>.txt in the current folder; progress on stdout.
//
// Moves: add f = ab, removing one S-edge at each saturated end; if both ends lose an edge (ac, bd), also try to
// add cd (the double swap ab, cd for ac, bd keeps all degrees).  gain/loss tables are kept incrementally.
//
// Seeds: thread i uses (time(0) % 100000)*10 + i.  Cooling follows the wall clock, so runs are NOT reproducible.
// Recorded runs (4 threads, shared machine), with an earlier build in which thread 4 started from a rounded LP point:
//   excess 200: SECONDS 500, START = an excess-220 state, thread 3 (seed 152433): TSTART 250, MIX 60, INC 20.
//   excess 188: START = that excess-200 state, thread 3 (seed 158493): TSTART about 300, reached before 641 s at T = 197.
//               Its exact command line was not recorded; my notes say INC was at least 40.
//   excess 181: from the 188 state, by exchange MILPs (HiGHS; script not committed): 188 -> 184 -> 181.
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std; typedef long long ll;
template<class T> vector<T> rd(const char*f){ifstream s(f,ios::binary|ios::ate);size_t z=s.tellg();vector<T>v(z/sizeof(T));s.seekg(0);s.read((char*)v.data(),z);return v;}
int n,P,Q,T4,CAP=5;vector<int>inv,qof,st_;vector<ll>prs;vector<int>rowid;vector<short>rq;vector<int>b0,rowp,sites;int R;
vector<int>pi_,pj_;mutex mu;int AGE=40;double TE=50;double SM=2;string init;atomic<int>gbest{1<<30};double TL;chrono::steady_clock::time_point t0;
double el(){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}
vector<int>nid;vector<ll>oprs;int pid(int a,int b){if(a>b)swap(a,b);ll c=(ll)a*n+b;auto it=lower_bound(oprs.begin(),oprs.end(),c);return it!=oprs.end()&&*it==c?nid[it-oprs.begin()]:-1;}

vector<int>PT;
struct S{ mt19937_64 rng;vector<unsigned char>cov,sx;vector<int>load,cap,w,gain;vector<int>loss;vector<char>A,B,in;vector<vector<int>>adj;vector<ll>tabu;vector<int>cnt,tl,fl;vector<char>inf;ll it=0;ll wex=0;
 S(int seed):rng(seed),cov(Q),sx(Q),load(R),cap(b0),w(R,100),gain(P),loss(P),A(R,1),B(R,1),in(P),adj(n),tabu(P),cnt(R),inf(R){
  for(int r=0;r<R;r++)load[r]=st_[rowp[r]+1]-st_[rowp[r]];
  for(int q=0;q<Q;q++){int W=0;for(int a=0;a<6;a++){int r=rq[6*(size_t)q+a];if(r<0)break;W+=100;}for(int a=0;a<6;a++)gain[inv[6*(size_t)q+a]]+=W;}}
 static int ex(int l){return l>=T4?l-T4+1:0;}
 int wa(int q){int W=0;const short*x=&rq[6*(size_t)q];for(int a=0;a<6&&x[a]>=0;a++)if(A[x[a]])W+=w[x[a]];return W;}
 int wb(int q){int W=0;const short*x=&rq[6*(size_t)q];for(int a=0;a<6&&x[a]>=0;a++)if(B[x[a]])W+=w[x[a]];return W;}
 void gq(int q,int W){if(W){int*x=&inv[6*(size_t)q];for(int a=0;a<6;a++)gain[x[a]]+=W;}}
 void ld(int q,int d){const short*x=&rq[6*(size_t)q];for(int a=0;a<6&&x[a]>=0;a++){load[x[a]]+=d;if(!inf[x[a]]){inf[x[a]]=1;fl.push_back(x[a]);}}}
 void sA(int r,int dw){int p=rowp[r];for(int k=st_[p];k<st_[p+1];k++){int q=qof[k]/6;if(!cov[q])gq(q,dw);}}
 void sB(int r,int dw){int p=rowp[r];for(int k=st_[p];k<st_[p+1];k++){int q=qof[k]/6;if(cov[q]==1)loss[inv[6*(size_t)q+sx[q]]]+=dw;}}
 void flips(){for(int r:fl){inf[r]=0;char a=load[r]>=T4,b=load[r]>=T4-1;if(a!=A[r]){sA(r,a?w[r]:-w[r]);A[r]=a;}if(b!=B[r]){sB(r,b?w[r]:-w[r]);B[r]=b;}}fl.clear();}
 void setw(int r,int nw){int d=nw-w[r];if(!d)return;if(A[r])sA(r,d);if(B[r])sB(r,d);w[r]=nw;}
 void add(int f,bool F=true){in[f]=1;for(int u:{pi_[f],pj_[f]}){adj[u].push_back(f);cap[u]--;}for(int k=st_[f];k<st_[f+1];k++){int i=qof[k],q=i/6,s=i%6;if(!cov[q]){gq(q,-wa(q));sx[q]=s;loss[f]+=wb(q);cov[q]=1;ld(q,-1);}else{if(cov[q]==1)loss[inv[6*(size_t)q+sx[q]]]-=wb(q);cov[q]++;sx[q]^=s;}}if(F)flips();}
 void rem(int f,bool F=true){in[f]=0;for(int u:{pi_[f],pj_[f]}){auto&v=adj[u];v.erase(find(v.begin(),v.end(),f));cap[u]++;}for(int k=st_[f];k<st_[f+1];k++){int i=qof[k],q=i/6,s=i%6;if(cov[q]==1){loss[f]-=wb(q);cov[q]=0;sx[q]=0;gq(q,wa(q));ld(q,1);}else{cov[q]--;sx[q]^=s;if(cov[q]==1)loss[inv[6*(size_t)q+sx[q]]]+=wb(q);}}if(F)flips();}
 int total(){int s=0;for(int r=0;r<R;r++)s+=ex(load[r]);return s;}
 // exact weighted change of swap (f in; g,h out), ignoring overlap of g/h with f's fourth pair only through counts
 ll delta(int f,int g,int h){tl.clear();for(int k=st_[f];k<st_[f+1];k++){int q=qof[k]/6;if(!cov[q])for(int a=0;a<6;a++){int r=rq[6*(size_t)q+a];if(r<0)break;if(!cnt[r])tl.push_back(r);cnt[r]--;if(!cnt[r])cnt[r]=0;}}
  for(int e:{g,h})if(e>=0)for(int k=st_[e];k<st_[e+1];k++){int q=qof[k]/6;if(cov[q]==1){bool hf=false;for(int a=0;a<6;a++)if(inv[6*(size_t)q+a]==f)hf=true;if(!hf)for(int a=0;a<6;a++){int r=rq[6*(size_t)q+a];if(r<0)break;tl.push_back(r);cnt[r]++;}}}
  ll s=0;for(int r:tl)if(cnt[r]){s+=(ll)w[r]*(ex(load[r])-ex(load[r]+cnt[r]));cnt[r]=0;}return s;}
 ll delta4(int f,int f2,int g,int h){tl.clear();auto has=[&](int q,int x){for(int a=0;a<6;a++)if(inv[6*(size_t)q+a]==x)return true;return false;};
  for(int e:{f,f2})for(int k=st_[e];k<st_[e+1];k++){int q=qof[k]/6;if(!cov[q]&&!(e==f2&&has(q,f)))for(int a=0;a<6;a++){int r=rq[6*(size_t)q+a];if(r<0)break;tl.push_back(r);cnt[r]--;}}
  for(int e:{g,h})for(int k=st_[e];k<st_[e+1];k++){int q=qof[k]/6;if((cov[q]==1||(cov[q]==2&&e==g&&has(q,h)))&&!has(q,f)&&!has(q,f2))for(int a=0;a<6;a++){int r=rq[6*(size_t)q+a];if(r<0)break;tl.push_back(r);cnt[r]++;}}
  ll s=0;for(int r:tl)if(cnt[r]){s+=(ll)w[r]*(ex(load[r])-ex(load[r]+cnt[r]));cnt[r]=0;}return s;}
 vector<int>gv,gc;int ver=1;
 int capg(int f){if(gv[f]==ver)return gc[f];tl.clear();for(int k=st_[f];k<st_[f+1];k++){int q=qof[k]/6;if(!cov[q])for(int a=0;a<6;a++){int r=rq[6*(size_t)q+a];if(r<0)break;if(!A[r])continue;if(!cnt[r]++)tl.push_back(r);}}
  ll g=0;for(int r:tl){g+=(ll)w[r]*min(cnt[r],load[r]-T4+1);cnt[r]=0;}gv[f]=ver;return gc[f]=(int)min(g,(ll)INT_MAX);}
 double raw(int f){double g=0;for(int k=st_[f];k<st_[f+1];k++){int q=qof[k]/6;if(!cov[q])for(int a=0;a<6;a++){int r=rq[6*(size_t)q+a];if(r<0)break;g+=load[r]>=T4?w[r]:load[r]>T4-200?exp((load[r]-T4)/30.0):0;}}return g;}
 void fill(){vector<int>fr;for(int v=0;v<n;v++)if(cap[v]>0)fr.push_back(v);vector<pair<double,int>>c;for(size_t i=0;i<fr.size();i++)for(size_t j=i+1;j<fr.size();j++){int f=pid(fr[i],fr[j]);if(f>=0&&!in[f]){double s=raw(f);if(s>0)c.push_back({s,f});}}
  sort(c.rbegin(),c.rend());for(auto&x:c){int f=x.second;if(cap[pi_[f]]>0&&cap[pj_[f]]>0)add(f);}}
 void greedy(){priority_queue<pair<int,int>>h;for(int f=0;f<P;f++)if(cap[pi_[f]]>0&&cap[pj_[f]]>0&&gain[f]>0)h.push({gain[f],f});while(!h.empty()){auto[s,f]=h.top();h.pop();if(in[f]||cap[pi_[f]]<=0||cap[pj_[f]]<=0||gain[f]<=0)continue;if(gain[f]<s){h.push({gain[f],f});continue;}add(f);}}
 void save(int e){lock_guard<mutex>l(mu);if(e<gbest){gbest=e;ofstream o("best.txt");for(int f=0;f<P;f++)if(in[f])o<<sites[pi_[f]]<<" "<<sites[pj_[f]]<<"\n";}}
};
vector<int>Ptt;vector<double>Pwi,Psm,Pt;
void sarun(int seed,double Th,double Tl,int mix,double winc){S s(seed);s.gv.assign(P,0);s.gc.assign(P,0);string in2=init;{ifstream f(in2);int a,b;map<int,int>ix;for(int i=0;i<n;i++)ix[sites[i]]=i;while(f>>a>>b){int g=pid(ix[a],ix[b]);if(g>=0)s.add(g);}}s.greedy();s.fill();
 int cur=s.total(),best=cur;double t1=el(),lp=t1,T=Th;printf("[%d] start %d %.0fs\n",seed,cur,t1);fflush(stdout);ll dbl=0,pr=0,ac=0,ex2=0;vector<int>ldv,pos(R,-1);
 auto upd=[&]{ldv.clear();for(int r=0;r<R;r++)if(s.load[r]>=T4)ldv.push_back(r);};upd();
 auto pick=[&](int u,bool mi){if(s.cap[u]>0)return -1;auto&v=s.adj[u];if(!mi)return v[s.rng()%v.size()];int b=v[0];for(int g:v)if(s.loss[g]<s.loss[b])b=g;return b;};
 int UP=(int)Tl;Tl=TE;while(gbest>0){pr++;if((pr&1023)==0){double e=el();if(e>TL)break;T=Th*pow(Tl/Th,(e-t1)/(TL-t1));if(e-lp>12){lp=e;printf("[%d] %.0fs T %.0f prop %lldk exact %lldk acc %lld (dbl %lld) cur %d rows %zu best %d\n",seed,e,T,pr/1000,ex2/1000,ac,dbl,cur,ldv.size(),best);fflush(stdout);}}
  if(ldv.empty()){s.save(0);break;}
  if(winc>0&&pr%UP==0){for(int r:ldv)s.setw(r,s.w[r]+(int)winc-(s.w[r]-100)/20),s.ver++;for(int x=0;x<R;x++)if(s.w[x]>100&&s.load[x]<T4-20&&s.rng()%4==0)s.setw(x,s.w[x]-(s.w[x]-100+9)/10);}
  int f;int z=s.rng()%100;if(z<mix){int r=ldv[s.rng()%ldv.size()],p=rowp[r];int k=st_[p]+s.rng()%(st_[p+1]-st_[p]);int q=qof[k]/6;if(s.cov[q])continue;f=inv[6*(size_t)q+s.rng()%6];}
  else if(z<mix+(100-mix)/8)f=rowp[s.rng()%R];else{int q=s.rng()%Q;f=inv[6*(size_t)q+s.rng()%6];}
  if(s.in[f]||b0[pi_[f]]<=0||b0[pj_[f]]<=0)continue;bool mi=s.rng()%4;int g=pick(pi_[f],mi),h=pick(pj_[f],mi);if(g==h)h=-1;
  double th=T*log((s.rng()%1000000+1)/1e6);int f2=-1;if(g>=0&&h>=0){int x=pi_[g]==pi_[f]?pj_[g]:pi_[g],y=pi_[h]==pj_[f]?pj_[h]:pi_[h];if(x!=y){f2=PT[(size_t)x*n+y];if(f2>=0&&s.in[f2])f2=-1;}}
  ll est=s.gain[f]+(f2>=0?s.gain[f2]:0)-(g>=0?s.loss[g]:0)-(h>=0?s.loss[h]:0);if(est<th)continue;
  if(s.gain[f]==0&&s.rng()%8)continue;{ll e2=s.capg(f)+(f2>=0?s.capg(f2):0)-(g>=0?s.loss[g]:0)-(h>=0?s.loss[h]:0);if(e2<th)continue;} ex2++;
  ll d=f2>=0?s.delta4(f,f2,g,h):s.delta(f,g,h);if(d<th)continue;ac++;s.ver++;
  if(g>=0)s.rem(g,false);if(h>=0)s.rem(h,false);s.add(f,f2<0);if(f2>=0)s.add(f2);cur=s.total();upd();dbl+=f2>=0;if(cur<best){best=cur;if(cur<gbest)s.save(cur);}
  
  if(ac%5000==0){s.fill();cur=s.total();upd();}
 }
 {ofstream o("end"+to_string(seed%10)+".txt");for(int f=0;f<P;f++)if(s.in[f])o<<sites[pi_[f]]<<" "<<sites[pj_[f]]<<"\n";}
 printf("[%d] END w%g T %g->%g mix %d best %d cur %d acc %lld\n",seed,winc,Th,Tl,mix,best,cur,ac);}
int main(int c,char**v){TL=atof(v[1]);if(c>2)init=v[2];if(init=="-")init="";for(int i=3;i<c;i+=4){Pt.push_back(atof(v[i+3]));Ptt.push_back(atoi(v[i]));Pwi.push_back(atof(v[i+1]));Psm.push_back(atof(v[i+2]));}t0=chrono::steady_clock::now();auto h=rd<ll>("hdr.bin");n=h[0];P=h[1];Q=h[2];T4=h[3];inv=rd<int>("inv.bin");prs=rd<ll>("pairs.bin");auto rw=rd<char>("row.bin");auto d=rd<int>("deg.bin");
 {vector<int>key(Q,INT_MAX);vector<int>o;for(int q=0;q<Q;q++)for(int a=0;a<6;a++){int f=inv[6*(size_t)q+a];if(rw[f])key[q]=min(key[q],f);}
  for(int q=0;q<Q;q++)if(key[q]<INT_MAX)o.push_back(q);stable_sort(o.begin(),o.end(),[&](int a,int b){return key[a]<key[b];});
  nid.assign(P,-1);int c2=0;vector<int>iv(6*o.size());for(size_t i=0;i<o.size();i++)for(int a=0;a<6;a++){int f=inv[6*(size_t)o[i]+a];if(nid[f]<0)nid[f]=c2++;iv[6*i+a]=nid[f];}
  oprs=prs;vector<ll>np(c2);vector<char>nr(c2);for(int f=0;f<P;f++)if(nid[f]>=0){np[nid[f]]=prs[f];nr[nid[f]]=rw[f];}prs=np;rw=nr;inv=iv;P=c2;Q=o.size();printf("Q %d P %d\n",Q,P);}
 auto si=rd<ll>("sites.bin");sites.assign(si.begin(),si.end());
 pi_.resize(P);pj_.resize(P);for(int f=0;f<P;f++){pi_[f]=prs[f]/n;pj_[f]=prs[f]%n;}PT.assign((size_t)n*n,-1);for(int f=0;f<P;f++)PT[(size_t)pi_[f]*n+pj_[f]]=PT[(size_t)pj_[f]*n+pi_[f]]=f;b0.resize(n);for(int i=0;i<n;i++)b0[i]=CAP-d[i];
 st_.assign(P+1,0);for(int x:inv)st_[x+1]++;for(int i=0;i<P;i++)st_[i+1]+=st_[i];qof.resize(inv.size());{auto p=st_;for(size_t i=0;i<inv.size();i++)qof[p[inv[i]]++]=i;}
 rowid.assign(P,-1);R=0;for(int f=0;f<P;f++)if(rw[f]){rowid[f]=R++;rowp.push_back(f);}
 rq.assign((size_t)6*Q,-1);for(int q=0;q<Q;q++){int a=0;for(int k=0;k<6;k++){int r=rowid[inv[6*(size_t)q+k]];if(r>=0)rq[6*(size_t)q+a++]=r;}}
 printf("loaded %.0fs R=%d\n",el(),R);fflush(stdout);
 int base=time(0)%100000*10;vector<thread>t;for(size_t i=0;i<Ptt.size();i++)t.emplace_back(sarun,base+(int)i+1,(double)Ptt[i],Pwi[i],(int)Psm[i],Pt[i]);for(auto&x:t)x.join();printf("gbest %d\n",(int)gbest);}
