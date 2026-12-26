// third.cpp - independent check of the no-four-on-a-circle values. Written from the definitions only.
// Cells p = x*N+y. Rows are 16-bit lanes of a 256-bit vector, bit y = column y.
// usage: ./t T list            print every T-point set up to symmetry (count only with "count")
//        ./t T run I M LOG     cases with index % M == I, one log line per case
//        ./t T est SECS        Knuth estimate of the tree size
#include <immintrin.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <set>
#include <array>
#include <string>
#include <algorithm>
#include <random>
#include <chrono>
#include <sys/mman.h>
#include <sys/wait.h>
#include <atomic>
using namespace std; typedef uint32_t u32; typedef uint64_t u64; typedef __m256i V;
#ifndef N
#define N 11
#endif
#ifndef KINC
#define KINC 9
#endif
constexpr int C=N*N; static int T;
static V *TB; static V bitv[C], bitT[C]; static u32 sums[1<<N];
static inline V tb(int p,int a,int b){return _mm256_load_si256(TB+((size_t)p*C+a)*C+b);}
static inline bool has(V v,int p){alignas(32) uint16_t w[16];_mm256_store_si256((V*)w,v);return w[p/N]>>(p%N)&1;}
static inline V transpose(V a){ // 16x16 bit matrix
  const V g=_mm256_setr_epi8(14,12,10,8,6,4,2,0, 30,28,26,24,22,20,18,16, 15,13,11,9,7,5,3,1, 31,29,27,25,23,21,19,17);
  V b=_mm256_permutexvar_epi8(g,a); // four 8x8 blocks, rows reversed inside each block
  const V id=_mm256_set1_epi64x(0x8040201008040201ull);
  b=_mm256_gf2p8affine_epi64_epi8(id,b,0); // transposed blocks (byte i = column 7-i or i, fixed below by the self test)
  const V h=_mm256_setr_epi8(0,8,1,9,2,10,3,11,4,12,5,13,6,14,7,15, 16,24,17,25,18,26,19,27,20,28,21,29,22,30,23,31);
  return _mm256_permutexvar_epi8(h,b); }
struct Dir{ __m256i c,av,cap; int a0,a1,a2,R; };
static inline int w3(int a1,int a2,int R){ int u=a1<R?a1:R; int v=(R-u)>>1; if(v>a2)v=a2; return u+v; }
static inline int bound(int k,V S,V A,u32 used,Dir&d){
  d.c=_mm256_popcnt_epi16(S); d.av=_mm256_popcnt_epi16(A); const V three=_mm256_set1_epi16(3),two=_mm256_set1_epi16(2),one=_mm256_set1_epi16(1);
  d.cap=_mm256_min_epi16(d.av,three);
  __m512i g=_mm512_i32gather_epi32(_mm512_cvtepu16_epi32(A),sums,4); g=_mm512_andnot_si512(_mm512_set1_epi32(used),g);
  __m512i r=_mm512_popcnt_epi32(g); __mmask16 r1=_mm512_test_epi32_mask(g,g), r2=_mm512_cmpgt_epi32_mask(r,_mm512_set1_epi32(1)), r3=_mm512_cmpgt_epi32_mask(r,_mm512_set1_epi32(2));
  V h=_mm256_or_si256(_mm512_castsi512_si256(g),_mm512_extracti64x4_epi64(g,1)); __m128i q=_mm_or_si128(_mm256_castsi256_si128(h),_mm256_extracti128_si256(h,1)); q=_mm_or_si128(q,_mm_shuffle_epi32(q,0x4e)); q=_mm_or_si128(q,_mm_shuffle_epi32(q,0xb1));
  d.R=__builtin_popcount(_mm_cvtsi128_si32(q));
  __mmask16 c0=_mm256_cmpeq_epi16_mask(d.c,_mm256_setzero_si256()),c1=_mm256_cmplt_epi16_mask(d.c,two),c2=_mm256_cmplt_epi16_mask(d.c,three),is2=_mm256_cmpeq_epi16_mask(d.c,two);
  __mmask16 k1=_mm256_cmpge_epi16_mask(d.cap,one),k2=_mm256_cmpge_epi16_mask(d.cap,two),k3=_mm256_cmpge_epi16_mask(d.cap,three);
  k2&=(__mmask16)(~c1|r1); k3&=k2&(__mmask16)((is2&r2)|(~is2&r3)|~c2); // a second point needs an unused sum in its row, a third needs 2 or 3 of them
  d.cap=_mm256_mask_min_epi16(d.cap,(__mmask16)~k3,d.cap,_mm256_max_epi16(two,d.c)); d.cap=_mm256_mask_min_epi16(d.cap,(__mmask16)~k2,d.cap,_mm256_max_epi16(one,d.c));
  d.a0=__builtin_popcount(c0&k1); d.a1=__builtin_popcount(c1&k2); d.a2=__builtin_popcount(c2&k3);
  return k+d.a0+w3(d.a1,d.a2,d.R); }
static int W0=5,WQ=2,WC=6; // branching weights, speed only
static inline void qtab(int k,const Dir&d,uint16_t*tab,uint8_t*qq){ // for each line type (c,cap): the least number of further points the line must get
  for(int i=0;i<16;i++){tab[i]=30000;qq[i]=0;}
  for(int c=0;c<3;c++)for(int cap=c+1;cap<=3;cap++){ int m=cap-c,q=m; for(int j=0;j<m;j++){ int e=c+j; int a0=d.a0-((c<1&&cap>=1)-(c<1&&e>=1)),a1=d.a1-((c<2&&cap>=2)-(c<2&&e>=2)),a2=d.a2-((cap>=3)-(e>=3)); if(k+a0+w3(a1,a2,d.R)>=T){q=j;break;} }
    qq[c*4+cap]=q; tab[c*4+cap]=1000+(q? -W0*(q-1)-WQ*q : WC); } }
static u64 nodes; static int St_[64]; static V U[32][C]; static bool est; static double wsum; static mt19937_64 rng(12345);
typedef array<uint16_t,N> Set; static set<Set> found; static u64 hits; static bool keep=true;
static Set canon(const int*s){ Set best; bool first=true; for(int g=0;g<8;g++){ Set w{}; for(int i=0;i<T;i++){ int x=s[i]/N,y=s[i]%N; if(g&1)x=N-1-x; if(g&2)y=N-1-y; if(g&4)swap(x,y); w[x]|=1<<y; } if(first||w<best){best=w;first=false;} } return best; }
static inline int pickline(int k,const Dir&d,V F,int&best,int&q){ alignas(32) uint16_t tab[16]; uint8_t qq[16]; qtab(k,d,tab,qq);
  V t=_mm256_add_epi16(_mm256_slli_epi16(d.c,2),d.cap); V f=_mm256_popcnt_epi16(F); V sc=_mm256_permutexvar_epi16(t,_mm256_load_si256((V*)tab)); sc=_mm256_add_epi16(sc,_mm256_mullo_epi16(f,_mm256_set1_epi16(W0)));
  sc=_mm256_mask_mov_epi16(sc,_mm256_cmpeq_epi16_mask(f,_mm256_setzero_si256()),_mm256_set1_epi16(-1));
  __m128i a=_mm_minpos_epu16(_mm256_castsi256_si128(sc)),b=_mm_minpos_epu16(_mm256_extracti128_si256(sc,1)); int va=_mm_extract_epi16(a,0),vb=_mm_extract_epi16(b,0); int ln; if(va<=vb){best=va;ln=_mm_extract_epi16(a,1);} else {best=vb;ln=8+_mm_extract_epi16(b,1);}
  alignas(32) uint16_t tt[16]; _mm256_store_si256((V*)tt,t); q=qq[tt[ln]&15]; return ln; }
static void go(int k,int m,V S,V St,V F,u32 ur,u32 uc,double w){
  for(;;){ if(est)wsum+=w; else nodes++;
    if(k==T){ hits++; if(keep&&!est)found.insert(canon(St_)); return; }
    Dir dr,dc; if(bound(k,S,_mm256_or_si256(S,F),ur,dr)<T) return; V Ft=transpose(F); if(bound(k,St,_mm256_or_si256(St,Ft),uc,dc)<T) return;
    // cells of lines whose cap equals their count are useless: drop them (cap may be below the number of free cells)
    if(_mm256_testz_si256(F,F)) return;
    int b1,q1,b2,q2; int l1=pickline(k,dr,F,b1,q1),l2=pickline(k,dc,Ft,b2,q2); bool row=b1<=b2; int l=row?l1:l2,q=row?q1:q2;
    alignas(32) uint16_t fw[16]; _mm256_store_si256((V*)fw,row?F:Ft); u32 L=fw[l]; int f=__builtin_popcount(L); int nb=q? f-q+1 : f; if(nb<0)nb=0;
    if(k<=KINC&&m<k){ alignas(32) uint16_t rw[16]; _mm256_store_si256((V*)rw,F); int s=St_[k-1]; for(int x=0;x<N;x++)for(u32 z=rw[x];z;z&=z-1){ int p=x*N+__builtin_ctz(z); V b=U[m][p]; for(int i=m;i<k;i++)for(int a=0;a<i;a++) b=_mm256_or_si256(b,tb(p,St_[i],St_[a])); U[k][p]=b; } m=k; (void)s; }
    int tot=nb+(q==0),pick=-1; if(est){ if(!tot)return; pick=rng()%tot; }
    for(int i=0;i<nb;i++,L&=L-1){ int y=__builtin_ctz(L); int p=row?l*N+y:y*N+l; F=_mm256_andnot_si256(bitv[p],F); if(est&&i!=pick) continue;
      V b=U[m][p]; for(int j=m;j<k;j++){ const V*tp=TB+((size_t)p*C+St_[j])*C; for(int a=0;a<j;a++) b=_mm256_or_si256(b,_mm256_load_si256(tp+St_[a])); }
      V S2=_mm256_or_si256(S,bitv[p]),St2=_mm256_or_si256(St,bitT[p]); alignas(32) uint16_t a1[16],a2[16]; _mm256_store_si256((V*)a1,S2); _mm256_store_si256((V*)a2,St2);
      St_[k]=p; go(k+1,m,S2,St2,_mm256_andnot_si256(b,F),ur|sums[a1[p/N]],uc|sums[a2[p%N]],w*tot); if(est)return; }
    if(q) return; w*=tot; } }
struct Case{ vector<int> S; V F; }; static vector<Case> cases;
static int img(int g,int p){ int x=p/N,y=p%N; if(g&1)x=N-1-x; if(g&2)y=N-1-y; if(g&4)swap(x,y); return x*N+y; }
static V blocked(const vector<int>&S,int p){ V b=_mm256_setzero_si256(); for(size_t i=0;i<S.size();i++)for(size_t j=0;j<i;j++) b=_mm256_or_si256(b,tb(p,S[i],S[j])); return b; }
static void split(vector<int> S,V F,vector<int> G,const vector<int>&ord){ if(G.size()==1){ cases.push_back({S,F}); return; }
  vector<char> seen(C,0); for(int p:ord) if(has(F,p)&&!seen[p]){ vector<int> H; for(int g:G){ if(img(g,p)==p) H.push_back(g); } V rest=_mm256_andnot_si256(bitv[p],F); vector<int> S2=S; S2.push_back(p); split(S2,_mm256_andnot_si256(blocked(S,p),rest),H,ord); for(int g:G){ int r=img(g,p); seen[r]=1; F=_mm256_andnot_si256(bitv[r],F);} } }
static void runcase(const Case&c,double w){ V S=_mm256_setzero_si256(),St=S; for(size_t i=0;i<c.S.size();i++){ St_[i]=c.S[i]; S=_mm256_or_si256(S,bitv[c.S[i]]); St=_mm256_or_si256(St,bitT[c.S[i]]); }
  alignas(32) uint16_t a[16],b[16]; _mm256_store_si256((V*)a,S); _mm256_store_si256((V*)b,St); u32 ur=0,uc=0; for(int i=0;i<N;i++){ur|=sums[a[i]];uc|=sums[b[i]];} go(c.S.size(),0,S,St,c.F,ur,uc,w); }
int main(int ac,char**av){ T=atoi(av[1]); string mode=av[2]; if(getenv("W")){ sscanf(getenv("W"),"%d,%d,%d",&W0,&WQ,&WC); }
  TB=(V*)aligned_alloc(2<<20,((size_t)C*C*C*32+(2<<20)-1)>>21<<21); madvise(TB,((size_t)C*C*C*32+(2<<20)-1)>>21<<21,MADV_HUGEPAGE); memset(TB,0,(size_t)C*C*C*32);
  for(int p=0;p<C;p++){ alignas(32) uint16_t w[16]={0}; w[p/N]=1<<(p%N); bitv[p]=_mm256_load_si256((V*)w); memset(w,0,32); w[p%N]=1<<(p/N); bitT[p]=_mm256_load_si256((V*)w); }
  for(int p=0;p<C;p++){ V t=transpose(bitv[p]); if(!_mm256_testz_si256(_mm256_xor_si256(t,bitT[p]),_mm256_set1_epi8(-1))){ puts("transpose broken"); return 1; } }
  for(u32 m=0;m<(1u<<N);m++){ u32 s=0; for(int a=0;a<N;a++)if(m>>a&1)for(int b=0;b<a;b++)if(m>>b&1)s|=1u<<(a+b); sums[m]=s; }
  // circle or line through a,b,p: compare the equation u*(x^2+y^2)+v*x+w*y+t=0 built from three points
  for(int p=0;p<C;p++)for(int a=0;a<p;a++)for(int b=0;b<a;b++){ long x1=p/N,y1=p%N,x2=a/N,y2=a%N,x3=b/N,y3=b%N; long z1=x1*x1+y1*y1,z2=x2*x2+y2*y2,z3=x3*x3+y3*y3;
    long u=x1*(y2-y3)-y1*(x2-x3)+(x2*y3-x3*y2), v=-(z1*(y2-y3)-y1*(z2-z3)+(z2*y3-z3*y2)), w=z1*(x2-x3)-x1*(z2-z3)+(z2*x3-z3*x2), t=-(z1*(x2*y3-x3*y2)-x1*(z2*y3-z3*y2)+y1*(z2*x3-z3*x2));
    alignas(32) uint16_t q[16]={0}; for(int c=0;c<C;c++){ long x=c/N,y=c%N; if(u*(x*x+y*y)+v*x+w*y+t==0) q[x]|=1<<y; } if(!(q[p/N]>>(p%N)&1)||!(q[a/N]>>(a%N)&1)||!(q[b/N]>>(b%N)&1)){puts("circle table broken");return 1;}
    q[p/N]&=~(1<<(p%N)); q[a/N]&=~(1<<(a%N)); q[b/N]&=~(1<<(b%N)); V m=_mm256_load_si256((V*)q); int i[3]={p,a,b}; int pm[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}}; for(auto&z:pm) TB[((size_t)i[z[0]]*C+i[z[1]])*C+i[z[2]]]=m; }
#ifdef IT
  // variant: no four on a line, no isosceles trapezium (rectangles included): two disjoint pairs with the same perpendicular bisector
  { auto refl=[&](int q,int a,int b)->int{ // mirror image of q in the perpendicular bisector of a,b, or -1
      long dx=b/N-a/N,dy=b%N-a%N,L=dx*dx+dy*dy; long px=2*(q/N)-(a/N+b/N),py=2*(q%N)-(a%N+b%N); long t=px*dx+py*dy; // image = q - t*d/L
      if((t*dx)%L||(t*dy)%L) return -1; long x=q/N-t*dx/L,y=q%N-t*dy/L; if(x<0||y<0||x>=N||y>=N) return -1; return x*N+y; };
    for(int p=0;p<C;p++)for(int a=0;a<p;a++)for(int b=0;b<a;b++){ long cr=(long)(a/N-p/N)*(b%N-p%N)-(long)(a%N-p%N)*(b/N-p/N); V m=tb(p,a,b); if(cr){ m=_mm256_setzero_si256(); int r[3]={refl(p,a,b),refl(a,p,b),refl(b,p,a)}; for(int z:r) if(z>=0&&z!=p&&z!=a&&z!=b) m=_mm256_or_si256(m,bitv[z]); if(!_mm256_testz_si256(_mm256_andnot_si256(tb(p,a,b),m),_mm256_set1_epi8(-1))){puts("trapezium not cyclic");return 1;} }
      int i[3]={p,a,b}; int pm[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}}; for(auto&z:pm) TB[((size_t)i[z[0]]*C+i[z[1]])*C+i[z[2]]]=m; } }
#endif
  for(int p=0;p<C;p++) U[0][p]=_mm256_setzero_si256();
  vector<int> ord(C); for(int i=0;i<C;i++)ord[i]=i; auto dist=[&](int p){int x=2*(p/N)-(N-1),y=2*(p%N)-(N-1);return x*x+y*y;}; stable_sort(ord.begin(),ord.end(),[&](int a,int b){return dist(a)<dist(b);});
  V all=_mm256_setzero_si256(); for(int p=0;p<C;p++)all=_mm256_or_si256(all,bitv[p]); split({},all,{0,1,2,3,4,5,6,7},ord);
  auto badquads=[&](const vector<int>&P){ vector<array<int,4>> q; int k=P.size(); for(int a=0;a<k;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++)for(int d=0;d<c;d++) if(has(tb(P[a],P[b],P[c]),P[d])) q.push_back({P[a],P[b],P[c],P[d]}); return q; };
  // pairs inside rows and inside columns must have different sums, otherwise the pair bound rightly excludes the set
  auto pairsok=[&](const vector<int>&P){ for(int d=0;d<2;d++){ int ln[N]={0}; for(int p:P) if(++ln[d?p%N:p/N]>3) return false; set<int> u; for(size_t i=0;i<P.size();i++)for(size_t j=0;j<i;j++){ int x1=d?P[i]%N:P[i]/N,x2=d?P[j]%N:P[j]/N,y1=d?P[i]/N:P[i]%N,y2=d?P[j]/N:P[j]%N; if(x1==x2&&!u.insert(y1+y2).second) return false; } } return true; };
  if(mode=="near"){ // near COUNT SEED MAXBAD: T-point sets with at most MAXBAD bad quadruples, by simulated annealing
    int want=atoi(av[3]); rng.seed(atoi(av[4])); int maxbad=atoi(av[5]); set<Set> got; auto u01=[&]{return (rng()>>11)*0x1p-53;};
    while((int)got.size()<want){ vector<int> P(C); for(int i=0;i<C;i++)P[i]=i; shuffle(P.begin(),P.end(),rng); V S=_mm256_setzero_si256(); for(int i=0;i<T;i++)S=_mm256_or_si256(S,bitv[P[i]]);
      auto cnt=[&](int q,int skip){ int s=0; for(int i=0;i<T;i++)if(i!=skip)for(int j=0;j<i;j++)if(j!=skip){ V m=_mm256_and_si256(tb(q,P[i],P[j]),S); alignas(32) u64 w[4]; _mm256_store_si256((V*)w,m); s+=__builtin_popcountll(w[0])+__builtin_popcountll(w[1])+__builtin_popcountll(w[2])+__builtin_popcountll(w[3]); } return s/3; };
      for(int it=0;it<400000;it++){ double temp=0.9*pow(0.12/0.9,it/400000.0); int i=rng()%T,j=T+rng()%(C-T); S=_mm256_andnot_si256(bitv[P[i]],S); int d=cnt(P[j],i)-cnt(P[i],i); if(d<=0||u01()<exp(-d/temp)) swap(P[i],P[j]); S=_mm256_or_si256(S,bitv[P[i]]); }
      vector<int> Q(P.begin(),P.begin()+T); auto bq=badquads(Q); if((int)bq.size()<=maxbad&&pairsok(Q)){ int st[64]; copy(Q.begin(),Q.end(),st); if(got.insert(canon(st)).second){ for(int p:Q)printf("%d ",p); printf("# bad quadruples %zu\n",bq.size()); fflush(stdout);} } }
    return 0; }
  if(mode=="hide"){ // hide FILE EXTRA SEED: every set in FILE must be found among EXTRA random free cells; its own bad quadruples are switched off first
    int extra=atoi(av[4]); rng.seed(atoi(av[5])); FILE*f=fopen(av[3],"r"); char ln[4096]; int sets_=0,ok=0,runs=0,okruns=0; keep=false;
    while(fgets(ln,4096,f)){ vector<int> P; char*q=ln; for(;;){ char*e; long v=strtol(q,&e,10); if(e==q)break; P.push_back(v); q=e; } if((int)P.size()!=T) continue; if(!pairsok(P)){ puts("skipped: four in a row or column, or two pairs with the same middle"); continue; } sets_++;
      vector<array<int,3>> idx; vector<V> old; for(auto&b:badquads(P))for(int g=0;g<8;g++)for(int z=0;z<4;z++){ int t[3],n=0; for(int y=0;y<4;y++)if(y!=z)t[n++]=img(g,b[y]); int pm[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}}; for(auto&m:pm){ V&e=TB[((size_t)t[m[0]]*C+t[m[1]])*C+t[m[2]]]; idx.push_back({t[m[0]],t[m[1]],t[m[2]]}); old.push_back(e); e=_mm256_andnot_si256(bitv[img(g,b[z])],e); } }
      cases.clear(); split({},all,{0,1,2,3,4,5,6,7},ord); bool any=false,good=true;
      for(int g=0;g<8;g++){ V I=_mm256_setzero_si256(); for(int p:P)I=_mm256_or_si256(I,bitv[img(g,p)]); for(auto&c:cases){ V R=c.F; bool in=true; for(int p:c.S){ in&=has(I,p); R=_mm256_or_si256(R,bitv[p]); } if(!in||!_mm256_testz_si256(_mm256_andnot_si256(R,I),_mm256_set1_epi8(-1))) continue;
          V K=I; for(int e=0;e<extra;e++)K=_mm256_or_si256(K,bitv[rng()%C]); Case d=c; d.F=_mm256_and_si256(c.F,K); u64 h=hits; runcase(d,1); runs++; any=true; if(hits>h)okruns++; else good=false; } }
      if(any&&good) ok++; else printf("NOT FOUND: %s",ln); for(size_t i=old.size();i-->0;) TB[((size_t)idx[i][0]*C+idx[i][1])*C+idx[i][2]]=old[i]; }
    printf("n=%d T=%d hidden sets %d, found %d; runs %d, found %d\n",N,T,sets_,ok,runs,okruns); return ok==sets_?0:1; }
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  if(mode=="list"||mode=="count"){ for(auto&c:cases) runcase(c,1); printf("n=%d T=%d cases=%zu inequivalent sets=%zu nodes=%lu secs=%.2f (%.1fM/s)\n",N,T,cases.size(),found.size(),nodes,el(),nodes/el()/1e6); if(mode=="list")for(auto&s:found){for(int x=0;x<N;x++)printf("%d%c",s[x],x==N-1?'\n':' ');} }
  else if(mode=="est"){ est=true; double secs=atof(av[3]),s=0,s2=0; long k=0; while(el()<secs){ wsum=0; for(auto&c:cases) runcase(c,1); s+=wsum; s2+=wsum*wsum; k++; } double m=s/k; printf("n=%d T=%d cases=%zu estimate %.3g +- %.2g nodes (%ld samples)\n",N,T,cases.size(),m,sqrt((s2/k-m*m)/k),k); }
  else if(mode=="par"){ // par J LOGPREFIX: J processes share the cases, resumable; one line per finished case
    int J=atoi(av[3]); string pre=av[4]; vector<char> done(cases.size(),0); for(int j=0;j<J;j++){ FILE*f=fopen((pre+"_"+to_string(j)+".log").c_str(),"r"); if(!f)continue; char ln[256]; size_t c; while(fgets(ln,256,f)) if(sscanf(ln,"case %zu found",&c)==1&&strstr(ln," end\n")) done[c]=1; fclose(f); }
    auto*next=(atomic<size_t>*)mmap(0,4096,PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANONYMOUS,-1,0); next->store(0);
    for(int j=0;j<J;j++) if(!fork()){ FILE*lg=fopen((pre+"_"+to_string(j)+".log").c_str(),"a"); for(;;){ size_t i=next->fetch_add(1); if(i>=cases.size())break; if(done[i])continue; u64 n0=nodes,h0=hits; double e=el(); runcase(cases[i],1); fprintf(lg,"case %zu found %lu nodes %lu secs %.2f end\n",i,hits-h0,nodes-n0,el()-e); fflush(lg);} fclose(lg); _exit(0);} 
    while(wait(0)>0); printf("n=%d T=%d all %zu cases handed out, %.0f s\n",N,T,cases.size(),el()); }
  else if(mode=="run"){ int I=atoi(av[3]),M=atoi(av[4]); FILE*lg=fopen(av[5],"a"); for(size_t i=0;i<cases.size();i++) if((int)(i%M)==I){ u64 n0=nodes,h0=hits; double e=el(); runcase(cases[i],1); fprintf(lg,"case %zu found %lu nodes %lu secs %.2f\n",i,hits-h0,nodes-n0,el()-e); fflush(lg);} } }
