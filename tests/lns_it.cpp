// lns_it.cpp - finds large valid sets for the second problem (no four on a line, no isosceles trapezium) by large neighbourhood search:
// remove some random points of a valid set, then search exhaustively (up to a node limit) for the best way to fill it up again.
// usage: lns_it N TARGET SECS SEED     prints every set with TARGET points as "SET (x,y) ..."
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
#include <algorithm>
using namespace std; typedef uint64_t u64; struct B{ u64 w[3]; };
static int n,C,TG; static vector<B> M; static mt19937_64 g;
static bool par(int ax,int ay,int bx,int by){ return ax*by==ay*bx; }
static bool bad(int p,int q,int r,int s){   // definition: on a line, or two disjoint pairs with the same perpendicular bisector
  int z[4]={p,q,r,s},x[4],y[4]; for(int i=0;i<4;i++){ x[i]=z[i]/n; y[i]=z[i]%n; }
  if(par(x[1]-x[0],y[1]-y[0],x[2]-x[0],y[2]-y[0])&&par(x[1]-x[0],y[1]-y[0],x[3]-x[0],y[3]-y[0])) return true;
  static const int P[3][4]={{0,1,2,3},{0,2,1,3},{0,3,1,2}};
  for(auto&k:P){ int a=k[0],b=k[1],c=k[2],d=k[3]; int A=x[a]-x[b],D=y[a]-y[b],E=x[a]*x[a]+y[a]*y[a]-x[b]*x[b]-y[b]*y[b],F=x[c]-x[d],G=y[c]-y[d],H=x[c]*x[c]+y[c]*y[c]-x[d]*x[d]-y[d]*y[d];
    if(A*G==D*F&&A*H==E*F&&D*H==E*G) return true; } return false; }
static vector<int> S,best; static long nodes,lim; static int need;
static inline B&mk(int p,int a,int b){ return M[(size_t)(p*C+a)*C+b]; }
static bool dfs(B av,int cap){   // av: cells that may still be chosen; look for `need` more points
  if((int)S.size()>(int)best.size()) best=S; if((int)S.size()>=need) return true; if(++nodes>lim) return false;
  int rc[16]={0},cc[16]={0},ra[16]={0},ca[16]={0}; for(int z:S){ rc[z/n]++; cc[z%n]++; } int l[144],k=0; for(int i=0;i<3;i++) for(u64 w=av.w[i];w;w&=w-1){ int z=64*i+__builtin_ctzll(w); l[k++]=z; ra[z/n]++; ca[z%n]++; }
  int u=0,v=0; for(int i=0;i<n;i++){ u+=min(3-rc[i],ra[i]); v+=min(3-cc[i],ca[i]); } int miss=need-(int)S.size(); if(min(u,v)<miss||k<miss) return false;
  shuffle(l,l+k,g); for(int i=0;i+miss<=k;i++){ int p=l[i]; av.w[p>>6]&=~(1ull<<(p&63)); B x=av; for(size_t a=0;a<S.size();a++) for(size_t b=0;b<a;b++){ B&m=mk(p,S[a],S[b]); x.w[0]&=~m.w[0]; x.w[1]&=~m.w[1]; x.w[2]&=~m.w[2]; }
    S.push_back(p); if(dfs(x,cap)) return true; S.pop_back(); if(nodes>lim) return false; } return false; }
int main(int c,char**v){ n=atoi(v[1]); TG=atoi(v[2]); double secs=atof(v[3]); g.seed(atoi(v[4])); C=n*n; M.assign((size_t)C*C*C,B{{0,0,0}});
  for(int a=0;a<C;a++)for(int b=a+1;b<C;b++)for(int d=b+1;d<C;d++)for(int e=d+1;e<C;e++) if(bad(a,b,d,e)){ int q[4]={a,b,d,e}; sort(q,q+4); do mk(q[0],q[1],q[2]).w[q[3]>>6]|=1ull<<(q[3]&63); while(next_permutation(q,q+4)); }
  auto t0=chrono::steady_clock::now(); auto el=[&]{ return chrono::duration<double>(chrono::steady_clock::now()-t0).count(); }; int top=0; long it=0; int cnt[200]={0};
  while(el()<secs){ vector<int> cur; long stall=0;   // one start
    while(el()<secs&&stall<40000){ it++; int m=cur.size(); int r=min(m,(int)(6+g()%8)); shuffle(cur.begin(),cur.end(),g); S.assign(cur.begin(),cur.end()-r); best=S;
      B av{{0,0,0}}; for(int z=0;z<C;z++) av.w[z>>6]|=1ull<<(z&63); for(int z:S) av.w[z>>6]&=~(1ull<<(z&63));
      for(size_t i=0;i<S.size();i++)for(size_t j=0;j<i;j++)for(size_t k=0;k<j;k++){ B&q=mk(S[i],S[j],S[k]); for(int w=0;w<3;w++) av.w[w]&=~q.w[w]; }
      need=m+(g()%4==0?0:1); if(need<1) need=1; nodes=0; lim=300; dfs(av,0);
      if((int)best.size()>m){ stall=0; cur=best; } else { stall++; if((int)best.size()==m) cur=best; }
      if((int)cur.size()>top){ top=cur.size(); fprintf(stderr,"%.0f s: %d points\n",el(),top); }
      if((int)cur.size()>=TG){ sort(cur.begin(),cur.end()); printf("SET"); for(int z:cur) printf(" (%d,%d)",z/n,z%n); puts(""); fflush(stdout); cnt[cur.size()]++; break; } } cnt[cur.size()]++; }
  fprintf(stderr,"n=%d: best %d, %ld steps\n",n,top,it); }
