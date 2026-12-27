// c4.cpp - exhaustive search: does the n x n grid contain `target` points with no four on a common circle or line?   (OEIS A395821)
//
// METHOD (structure follows a7ref2.cpp, the search used for a(7) = 18 of A280537)
//  * Lift (x,y) to (x, y, x*x+y*y). Four grid points lie on a common circle or line exactly when their lifts lie on one plane.
//    Adding a point therefore blocks every cell on a plane through it and two earlier points.
//  * Row bound (Thiele). A row holds at most 3 points. Two horizontal pairs with the same midpoint abscissa lie on a circle or a line, so all
//    horizontal pairs have different y1+y2, which takes only 2n-3 values. Hence sum over rows of C(r,2) <= 2n-3. The same holds for columns.
//    We count only the values y1+y2 that are unused and still achievable (function avail). Together with the points already placed and the
//    free cells left in each row this gives the largest total still reachable (function mx).
//  * We branch on the row or column with the fewest choices. A line may be closed (get no further point) only if the bound still allows it.
//  * Symmetry (8 symmetries of the square), two levels, as in a7ref2: a set is moved so that it contains the representative of the first cell
//    orbit it meets and avoids all earlier orbits; then the same with the stabiliser of that representative. Each pair of choices is one CASE.
//  * Endgame: once at most 64 cells are free they are relabelled and blocked sets become single 64-bit words.
//
// BUILD   clang++ -O3 -mcpu=native -std=c++17 -DNN=11 -o c4_n11 c4.cpp       with -DIT: no four on a line, no isosceles trapezium (A399894); only the rule for blocked cells changes
// USE     ./c4 T selftest              exhaustive check of the 16-bit plane test against exact integers
//         ./c4 T est SECS              unbiased estimate of the number of nodes (Knuth sampling)
//         ./c4 T list SECS             live cases with estimated size, largest first
//         ./c4 T case I [I ...]        run these cases to the end, one result line each
//         ./c4 T part I R M            run part R of M of case I (the parts of a case add up to the case)
//         ./c4 T run SHARD NSHARDS     run cases I with I % NSHARDS == SHARD
//         ./c4 T count SHARD NSHARDS   like run, and print canonical forms of all sets found
//         ./c4 T cases x               print every case: the two cells it contains and the cells it avoids (cell = x*n + y)
//         ./c4 T plant FILE            hidden-set test, one test per line: case number, then the allowed cells. Prints the sets found.
//                                      Built with -DEXEMPT, a line may go on with -1 and triples of cells: circles or lines through them are exempt.
#include <bits/stdc++.h>
#include <fstream>
#include <sstream>
#if defined(__ARM_NEON)
#include <arm_neon.h>
#endif
using namespace std;
typedef unsigned long long u64;
#ifndef NN
#define NN 11
#endif
#ifndef ORD1
#define ORD1 0
#endif
#ifndef ORD2
#define ORD2 0
#endif
#ifndef BUG      // -DBUG=1..4 puts one deliberate error into the program, to show that the tests notice it
#define BUG 0
#endif
#ifndef SCL
#define SCL 6
#endif
#ifdef IT
static const int RICH=1;
#else
static const int RICH=4;
#endif
static const int n=NN, N=n*n, W=(N+63)/64, MAXP=3*n+2;
static_assert(n<=12,"line masks are built for n <= 12");
static int target, PX[N],PY[N],PZ[N], lineOf[2][N];
static u64 rs=88172645463325252ULL; static inline uint32_t rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs>>16; }
static double now(){ static auto t0=chrono::steady_clock::now(); return chrono::duration<double>(chrono::steady_clock::now()-t0).count(); }

// ---- plane test on 64 cells: bit k set iff A*x+B*y+C*z==E modulo 2^16. Exact as long as every 4-point determinant is below 2^16 in size (selftest checks this).
static inline u64 block_plain(const int16_t*x,const int16_t*y,const int16_t*z,int A,int B,int C,int E){ u64 o=0; for(int k=0;k<64;k++) o|=(u64)((int16_t)(A*x[k]+B*y[k]+C*z[k]-E)==0)<<k; return o; }
#if defined(__ARM_NEON)
static inline u64 block(const int16_t*x,const int16_t*y,const int16_t*z,int A,int B,int C,int E){
  static const uint8_t wt[16]={1,2,4,8,16,32,64,128,1,2,4,8,16,32,64,128}; const uint8x16_t w=vld1q_u8(wt); const int16x8_t e=vdupq_n_s16((int16_t)E); uint8x16_t t[4];
  for(int i=0;i<4;i++){ uint16x8_t c[2]; for(int j=0;j<2;j++){ int q=16*i+8*j; int16x8_t r=vmulq_n_s16(vld1q_s16(x+q),(int16_t)A); r=vmlaq_n_s16(r,vld1q_s16(y+q),(int16_t)B); r=vmlaq_n_s16(r,vld1q_s16(z+q),(int16_t)C); c[j]=vceqq_s16(r,e); }
    t[i]=vandq_u8(vcombine_u8(vmovn_u16(c[0]),vmovn_u16(c[1])),w); }
  uint8x16_t s=vpaddq_u8(vpaddq_u8(t[0],t[1]),vpaddq_u8(t[2],t[3])); s=vpaddq_u8(s,s); return vgetq_lane_u64(vreinterpretq_u64_u8(s),0); }
#else
#define block block_plain
#endif
#ifdef EXEMPT   // hidden-set test only: circles or lines through these witness triples are allowed to hold four or more points
static vector<array<int,3>> exw; static inline bool exempt(int A,int B,int C,int E){ for(auto&w:exw){ bool on=true; for(int z:w) on&=A*PX[z]+B*PY[z]+C*PZ[z]==E; if(on) return true; } return false; }
#else
static inline bool exempt(int,int,int,int){ return false; }
#endif
#ifdef IT         // -DIT: the sister problem A399894. Four cells are bad if they lie on a line, or if two disjoint pairs of them have the same perpendicular bisector.
static inline bool samebis(int a,int b,int c,int d){ int ux=PX[b]-PX[a],uy=PY[b]-PY[a],vx=PX[d]-PX[c],vy=PY[d]-PY[c]; return ux*vy==uy*vx && ux*(PX[a]+PX[b]-PX[c]-PX[d])+uy*(PY[a]+PY[b]-PY[c]-PY[d])==0; }
static inline bool line3(int a,int b,int c){ return (PX[b]-PX[a])*(PY[c]-PY[a])==(PY[b]-PY[a])*(PX[c]-PX[a]); }
static inline bool bad4(int a,int b,int c,int d){ return (line3(a,b,c)&&line3(a,b,d))||samebis(a,b,c,d)||samebis(a,c,b,d)||samebis(a,d,b,c); }
static const int NOC=255,ONL=254; static uint8_t REF[N][N][N];   // REF[p][a][b]: mirror image of p in the perpendicular bisector of a and b. NOC: no other grid cell, ONL: p, a, b lie on a line
static void reftab(){ for(int a=0;a<N;a++) for(int b=0;b<N;b++) for(int p=0;p<N;p++){ REF[p][a][b]=NOC; if(p==a||p==b||a==b) continue; if(line3(p,a,b)){ REF[p][a][b]=ONL; continue; }
  int dx=PX[b]-PX[a],dy=PY[b]-PY[a],L=dx*dx+dy*dy,t=(2*PX[p]-PX[a]-PX[b])*dx+(2*PY[p]-PY[a]-PY[b])*dy; if(t==0||t*dx%L||t*dy%L) continue; int x=PX[p]-t*dx/L,y=PY[p]-t*dy/L; if(x>=0&&x<n&&y>=0&&y<n) REF[p][a][b]=x*n+y; } }
#ifdef EXEMPT     // hidden-set test only: these quadruples are allowed
static vector<array<int,4>> exq; template<class F> static inline void exempt4(int p,int a,int b,F f){ for(auto&q:exq){ int s=0,o=-1; for(int z:q) if(z==p||z==a||z==b) s++; else o=z; if(s==3) f(o); } }
static bool exemptq(int a,int b,int c,int d){ array<int,4> w={a,b,c,d}; sort(w.begin(),w.end()); for(auto q:exq){ sort(q.begin(),q.end()); if(q==w) return true; } return false; }
#else
template<class F> static inline void exempt4(int,int,int,F){} static inline bool exemptq(int,int,int,int){ return false; }
#endif
#endif
static inline void plane(int px,int py,int pz,int ax,int ay,int az,int bx,int by,int bz,int&A,int&B,int&C,int&E){
  int u0=ax-px,u1=ay-py,u2=az-pz,v0=bx-px,v1=by-py,v2=bz-pz; A=u1*v2-u2*v1; B=u2*v0-u0*v2; C=u0*v1-u1*v0; E=A*px+B*py+C*pz; }

// ---- largest number of points that can still be added, from the free cells per line and the pair budget R
// a0 = lines that can still get a first point (costs no pair), a1 = a second point (one pair), a2 = a third point (two pairs)
static inline int mx(int a0,int a1,int a2,int R){ if(BUG==1) R-=1; int s=a1<R?a1:R, t=(R-a1)>>1; if(t<0) t=0; if(t>a2) t=a2; return a0+s+t; }
// ---- state of all lines: 16 lanes per direction; lane l of direction 0 (1) is row (column) l; bit y = cell y of that line
struct Ln{ uint16x8_t v[4]; };                           // v[0..1] rows, v[2..3] columns
struct Pt{ alignas(16) uint16_t ch[2][16]; uint32_t used[2]; };   // points per line as masks; used values of y1+y2
static uint32_t SUMS[1<<n];                              // SUMS[mask] = all y1+y2 for two different cells of mask
static inline void put(Pt&p,int x,int y){ p.used[0]|=(uint32_t)p.ch[0][x]<<y; p.ch[0][x]|=1<<y; p.used[1]|=(uint32_t)p.ch[1][y]<<x; p.ch[1][y]|=1<<x; }
// type of a line = 4*points + min(3, points + free). Tables: does it count for a0, a1, a2 (see mx)?
alignas(16) static const uint8_t TA01[16]={0,1,17,17, 0,0,16,16, 0,0,0,0, 0,0,0,0}, TA2[16]={0,0,0,1, 0,0,0,1, 0,0,0,1, 0,0,0,0};
struct Info{ uint8x16_t f,ty; int a0,a1,a2,R; };
static inline void info(const Ln&F,const Pt&p,int d,Info&o){
  uint16x8_t c0=vld1q_u16(p.ch[d]),c1=vld1q_u16(p.ch[d]+8),g0=F.v[2*d],g1=F.v[2*d+1];
  uint8x16_t f=vcombine_u8(vmovn_u16(vpaddlq_u8(vcntq_u8(vreinterpretq_u8_u16(g0)))),vmovn_u16(vpaddlq_u8(vcntq_u8(vreinterpretq_u8_u16(g1)))));
  uint8x16_t c=vcombine_u8(vmovn_u16(vpaddlq_u8(vcntq_u8(vreinterpretq_u8_u16(c0)))),vmovn_u16(vpaddlq_u8(vcntq_u8(vreinterpretq_u8_u16(c1)))));
  uint8x16_t ty=vaddq_u8(vshlq_n_u8(c,2),vminq_u8(vaddq_u8(c,f),vdupq_n_u8(3))); int s=vaddvq_u8(vqtbl1q_u8(vld1q_u8(TA01),ty)); o.a0=s&15; o.a1=s>>4; o.a2=vaddvq_u8(vqtbl1q_u8(vld1q_u8(TA2),ty)); o.f=f; o.ty=ty;
  alignas(16) uint16_t a[16]; vst1q_u16(a,vorrq_u16(g0,c0)); vst1q_u16(a+8,vorrq_u16(g1,c1)); uint32_t av=0; for(int l=0;l<n;l++) av|=SUMS[a[l]]; o.R=__builtin_popcount(av&~p.used[d]); }
static inline bool okL(const Ln&F,const Pt&p,int m){ Info o; for(int d=0;d<2;d++){ info(F,p,d,o); if(mx(o.a0,o.a1,o.a2,o.R)<target-m) return false; } return true; }
// ---- branching rule, shared by both stages. m = points so far. false = prune. bd = -1: no free cell left
static inline bool choose(const Ln&F,const Pt&p,int m,int&bd,int&bl,int&k,bool&closing){
  const int need=target-m; int best=255; bd=-1; Info o[2]; for(int d=0;d<2;d++){ info(F,p,d,o[d]); if(mx(o[d].a0,o[d].a1,o[d].a2,o[d].R)<need) return false; }
  for(int d=0;d<2;d++){ const int a0=o[d].a0,a1=o[d].a1,a2=o[d].a2,R=o[d].R; alignas(16) uint8_t sc[16]; memset(sc,0,16);   // sc[type] + free cells = score of a line
    for(int q=0;q<3;q++) for(int cap=q+1;cap<=3;cap++){ int ad=0; for(;q+ad<cap;ad++){ int t=q+ad; if(mx(a0-(q==0&&t<1),a1-(q<=1&&cap>=2&&t<2),a2-(cap>=3&&t<3),R)>=need) break; } sc[4*q+cap]=ad==0?64+1+SCL:64+1-ad-(BUG==4&&q==1&&ad==1); }
    uint8x16_t v=vaddq_u8(o[d].f,vqtbl1q_u8(vld1q_u8(sc),o[d].ty)); v=vorrq_u8(v,vceqzq_u8(o[d].f)); int b=vminvq_u8(v); if(b<best){ best=b; bd=d; uint64_t w=vget_lane_u64(vreinterpret_u64_u8(vshrn_n_u16(vreinterpretq_u16_u8(vceqq_u8(v,vdupq_n_u8(b))),4)),0); bl=__builtin_ctzll(w)>>2;
      alignas(16) uint8_t ff[16],tt[16]; vst1q_u8(ff,o[d].f); vst1q_u8(tt,o[d].ty); int g=sc[tt[bl]]; closing=g==64+1+SCL; k=closing?ff[bl]:ff[bl]+g-64; } }
  return true; }

// ---- full-grid stage
struct B{ u64 w[W]; }; static B line[2][n]; alignas(64) static int16_t GX[64*W],GY[64*W],GZ[64*W];
static inline void clr(B&F,int x){ F.w[x>>6]&=~(1ULL<<(x&63)); } static inline bool has(const B&F,int x){ return F.w[x>>6]>>(x&63)&1; }
static inline int pc(const B&F){ int s=0; for(int i=0;i<W;i++) s+=__builtin_popcountll(F.w[i]); return s; }
#ifdef IT
static inline void planeOn(int p,int a,int b,B&out){ memset(&out,0,sizeof out); int r=REF[p][a][b];
  if(r==ONL){ int A=PY[a]-PY[p],Q=PX[p]-PX[a]; for(int i=0;i<W;i++) out.w[i]=block(GX+64*i,GY+64*i,GZ+64*i,A,Q,0,A*PX[p]+Q*PY[p]); }
  else for(int z:{r,(int)REF[a][p][b],(int)REF[b][p][a]}) if(z!=NOC) out.w[z>>6]|=1ULL<<(z&63);
  exempt4(p,a,b,[&](int o){ clr(out,o); }); }
#else
static inline void planeOn(int p,int a,int b,B&out){ int A,Q,C,E; plane(PX[p],PY[p],PZ[p],PX[a],PY[a],PZ[a],PX[b],PY[b],PZ[b],A,Q,C,E); if(exempt(A,Q,C,E)){ memset(&out,0,sizeof out); return; } for(int i=0;i<W;i++) out.w[i]=block(GX+64*i,GY+64*i,GZ+64*i,A,Q,C,E); }
#endif
struct St{ B F; Pt p; int m; int S[MAXP]; };
static Ln linesS(const St&s){ alignas(16) uint16_t a[32]; memset(a,0,sizeof a); for(int w=0;w<W;w++) for(u64 b=s.F.w[w];b;b&=b-1){ int x=w*64+__builtin_ctzll(b); a[PX[x]]|=1<<PY[x]; a[16+PY[x]]|=1<<PX[x]; } Ln o; for(int i=0;i<4;i++) o.v[i]=vld1q_u16(a+8*i); return o; }
static void add(const St&s,int p,St&t){ t.F=s.F; clr(t.F,p); for(int i=1;i<s.m;i++) for(int j=0;j<i;j++){ B q; planeOn(p,s.S[i],s.S[j],q); for(int w=0;w<W;w++) t.F.w[w]&=~q.w[w]; }
  t.p=s.p; put(t.p,PX[p],PY[p]); t.m=s.m+1; memcpy(t.S,s.S,sizeof(int)*s.m); t.S[s.m]=p; }

// ---- endgame stage, at most 64 free cells
struct CT{ int f,m0; alignas(64) int16_t X[64],Y[64],Z[64]; u64 L[2][n]; int sx[MAXP],sy[MAXP],sz[MAXP]; u64 A[64],haveA,T[64][64],haveT[64]; int id[64]; alignas(16) uint16_t K[11][64][32]; }; static CT ct;   // K: line masks of each 6-bit piece of the free set
#ifdef IT
static u64 IB[256];                                      // IB[cell] = its bit in the endgame, 0 if it is not free
static inline u64 pl(int px,int py,int,int ax,int ay,int,int bx,int by,int){ int p=px*n+py,a=ax*n+ay,b=bx*n+by,r=REF[p][a][b]; u64 o;
  if(r==ONL){ int A=ay-py,Q=px-ax; o=block(ct.X,ct.Y,ct.Z,A,Q,0,A*px+Q*py); } else o=IB[r]|IB[REF[a][p][b]]|IB[REF[b][p][a]];
  exempt4(p,a,b,[&](int z){ o&=~IB[z]; }); return o; }
#else
static inline u64 pl(int px,int py,int pz,int ax,int ay,int az,int bx,int by,int bz){ int A,Q,C,E; plane(px,py,pz,ax,ay,az,bx,by,bz,A,Q,C,E); if(exempt(A,Q,C,E)) return 0; return block(ct.X,ct.Y,ct.Z,A,Q,C,E); }
#endif
static inline u64 getA(int x){ if(ct.haveA>>x&1) return ct.A[x]; u64 m=1ULL<<x; for(int i=1;i<ct.m0;i++) for(int j=0;j<i;j++) m|=pl(ct.X[x],ct.Y[x],ct.Z[x],ct.sx[i],ct.sy[i],ct.sz[i],ct.sx[j],ct.sy[j],ct.sz[j]); ct.haveA|=1ULL<<x; return ct.A[x]=m; }
static inline u64 getT(int x,int y){ if(x>y) swap(x,y); if(ct.haveT[x]>>y&1) return ct.T[x][y]; u64 m=0; for(int i=0;i<ct.m0;i++) m|=pl(ct.X[x],ct.Y[x],ct.Z[x],ct.X[y],ct.Y[y],ct.Z[y],ct.sx[i],ct.sy[i],ct.sz[i]); ct.haveT[x]|=1ULL<<y; return ct.T[x][y]=m; }
struct Fr{ u64 F; Pt p; }; static int xs[MAXP];
static inline Ln lines(u64 F){ const uint16_t*k=ct.K[0][F&63]; Ln o; for(int i=0;i<4;i++) o.v[i]=vld1q_u16(k+8*i); for(int j=1;j<11;j++){ k=ct.K[j][F>>(6*j)&63]; for(int i=0;i<4;i++) o.v[i]=vorrq_u16(o.v[i],vld1q_u16(k+8*i)); } return o; }
static inline bool child(const Fr&s,int c,int j,Fr&t){ u64 F=s.F&~getA(c); for(int i=BUG==2;i<j;i++) F&=~getT(xs[i],c); t.F=F; t.p=s.p; put(t.p,ct.X[c],ct.Y[c]);
  if(j>=2){ if(!okL(lines(F),t.p,ct.m0+j+1)) return false; for(int i=1;i<j;i++) for(int h=0;h<i;h++) F&=~pl(ct.X[c],ct.Y[c],ct.Z[c],ct.X[xs[i]],ct.Y[xs[i]],ct.Z[xs[i]],ct.X[xs[h]],ct.Y[xs[h]],ct.Z[xs[h]]); t.F=F; } return true; }
static long long nodes=0,found=0,nodesG=0; static bool keep=false; static set<vector<int>> canon;
static int act(int g,int z){ int a=PX[z],b=PY[z]; if(g&4) swap(a,b); if(g&1) a=n-1-a; if(g&2) b=n-1-b; return a*n+b; }
static long long det4(int p,int q,int r,int t){ long long u0=PX[q]-PX[p],u1=PY[q]-PY[p],u2=PZ[q]-PZ[p],v0=PX[r]-PX[p],v1=PY[r]-PY[p],v2=PZ[r]-PZ[p],w0=PX[t]-PX[p],w1=PY[t]-PY[p],w2=PZ[t]-PZ[p]; return u0*(v1*w2-v2*w1)-u1*(v0*w2-v2*w0)+u2*(v0*w1-v1*w0); }
static void report(const vector<int>&S){ found++; for(size_t a=0;a<S.size();a++)for(size_t b=0;b<a;b++)for(size_t c=0;c<b;c++)for(size_t e=0;e<c;e++)
#ifdef IT
    if(bad4(S[a],S[b],S[c],S[e])&&!exemptq(S[a],S[b],S[c],S[e])){ puts("BUG: reported set is not valid"); exit(1); }
#else
    if(det4(S[a],S[b],S[c],S[e])==0){ int A,Q,C,E; plane(PX[S[a]],PY[S[a]],PZ[S[a]],PX[S[b]],PY[S[b]],PZ[S[b]],PX[S[c]],PY[S[c]],PZ[S[c]],A,Q,C,E); if(exempt(A,Q,C,E)) continue; puts("BUG: reported set is not valid"); exit(1); }
#endif
  if(!keep){ printf("SET"); for(int z:S) printf(" (%d,%d)",PX[z],PY[z]); puts(""); return; }
  vector<int> best; for(int g=0;g<8;g++){ vector<int> t; for(int z:S) t.push_back(act(g,z)); sort(t.begin(),t.end()); if(best.empty()||t<best) best=t; } canon.insert(best); }
static void recC(Fr&s,int j){ nodes++; if(ct.m0+j>=target){ vector<int> v; for(int i=0;i<ct.m0;i++) v.push_back(ct.sx[i]*n+ct.sy[i]); for(int i=0;i<j;i++) v.push_back(ct.id[xs[i]]); report(v); return; }
  while(true){ int d,l,k; bool cl; if(!choose(lines(s.F),s.p,ct.m0+j,d,l,k,cl)||d<0) return;
    for(int i=0;i<k;i++){ u64 q=s.F&ct.L[d][l]; if(!q) break; int c=__builtin_ctzll(q); Fr t; if(child(s,c,j,t)){ xs[j]=c; recC(t,j+1); } else nodes++; s.F&=~(1ULL<<c); } if(!cl) return; } }
static void enter(const St&s,Fr&r){ ct.f=0; ct.m0=s.m; memset(ct.L,0,sizeof ct.L); ct.haveA=0; r.F=0; for(int i=0;i<s.m;i++){ ct.sx[i]=PX[s.S[i]]; ct.sy[i]=PY[s.S[i]]; ct.sz[i]=PZ[s.S[i]]; }
  for(int w=0;w<W;w++) for(u64 b=s.F.w[w];b;b&=b-1){ int x=w*64+__builtin_ctzll(b),k=ct.f++; ct.id[k]=x; ct.X[k]=PX[x]; ct.Y[k]=PY[x]; ct.Z[k]=PZ[x]; for(int d=0;d<2;d++) ct.L[d][lineOf[d][x]]|=1ULL<<k; r.F|=1ULL<<k; }
#ifdef IT
  memset(IB,0,sizeof IB); for(int k=0;k<ct.f;k++) IB[ct.id[k]]=1ULL<<k;
#endif
  for(int k=ct.f;k<64;k++) ct.X[k]=ct.Y[k]=ct.Z[k]=0; memset(ct.haveT,0,sizeof ct.haveT); r.p=s.p;
  memset(ct.K,0,sizeof ct.K); for(int j=0;j<11;j++) for(int v=1;v<64;v++) for(int b=0;b<6;b++) if(v>>b&1){ int c=6*j+b; if(c<ct.f){ ct.K[j][v][ct.X[c]]|=1<<ct.Y[c]; ct.K[j][v][16+ct.Y[c]]|=1<<ct.X[c]; } } }

static int firstS(const St&s,int d,int l){ for(int w=0;w<W;w++){ u64 q=s.F.w[w]&line[d][l].w[w]; if(q) return w*64+__builtin_ctzll(q); } return -1; }
// a case can be split into spM parts: the subtrees that start at 4 points (or at the endgame, if that comes first) are numbered in search order
// and part spR takes numbers = spR mod spM. The few nodes above them are counted in part 0 only, so the parts add up to the whole case.
static int spM=1,spR=0; static long long spC=0;
static void recS(St&s,bool in=false){ bool eg=s.m>=3&&s.m<target&&pc(s.F)<=64; if(!in&&(eg||s.m>=4)){ if(spC++%spM!=spR) return; in=true; }
  if(eg){ Fr r; enter(s,r); recC(r,0); return; } if(in||spR==0){ nodes++; nodesG++; } if(s.m>=target){ if(in||spR==0) report(vector<int>(s.S,s.S+s.m)); return; }
  while(true){ int d,l,k; bool cl; if(!choose(linesS(s),s.p,s.m,d,l,k,cl)||d<0) return; St t; for(int i=0;i<k;i++){ int c=firstS(s,d,l); if(c<0) break; add(s,c,t); recS(t,in); clr(s.F,c); } if(!cl) return; } }

// ---- unbiased size estimate: follow one random branch, weight by the number of branches
static double knuth(St s){ double w=1,tot=0; while(!(s.m>=3&&pc(s.F)<=64)){ tot+=w; if(s.m>=target) return tot; int d,l,k; bool cl; if(!choose(linesS(s),s.p,s.m,d,l,k,cl)||d<0) return tot; int c=k+cl,r=rnd()%c; w*=c; int ch=-1; for(int i=0;i<=min(r,k-1);i++){ ch=firstS(s,d,l); if(i<r) clr(s.F,ch); } if(r>=k){ tot-=w; continue; } St t; add(s,ch,t); s=t; }
  Fr f; enter(s,f); int j=0; while(true){ tot+=w; if(ct.m0+j>=target) return tot; int d,l,k; bool cl; if(!choose(lines(f.F),f.p,ct.m0+j,d,l,k,cl)||d<0) return tot; int c=k+cl,r=rnd()%c; w*=c; int ch=-1; for(int i=0;i<=min(r,k-1);i++){ ch=__builtin_ctzll(f.F&ct.L[d][l]); if(i<r) f.F&=~(1ULL<<ch); } if(r>=k){ tot-=w; continue; } Fr t; if(!child(f,ch,j,t)) return tot+w; xs[j++]=ch; f=t; } }

int main(int argc,char**argv){
  string mode=argc>2?argv[2]:""; if(argc<3||(mode!="selftest"&&argc<4)||((mode=="run"||mode=="count")&&argc<5)){ puts("see the header of c4.cpp"); return 1; }
  target=atoi(argv[1]); if(target<4||target>3*n){ puts("bad target"); return 1; } setvbuf(stdout,0,_IOLBF,0); now();
  for(int i=0;i<64*W;i++) GX[i]=GY[i]=GZ[i]=0;            // padding cells are never free, so a hit there has no effect
  for(int i=0;i<N;i++){ PX[i]=i/n; PY[i]=i%n; PZ[i]=PX[i]*PX[i]+PY[i]*PY[i]; lineOf[0][i]=PX[i]; lineOf[1][i]=PY[i]; GX[i]=PX[i]; GY[i]=PY[i]; GZ[i]=PZ[i]; for(int d=0;d<2;d++) line[d][lineOf[d][i]].w[i>>6]|=1ULL<<(i&63); }
  for(int v=0;v<1<<n;v++) for(int a=0;a<n;a++) for(int b=0;b<a;b++) if((v>>a&1)&&(v>>b&1)) SUMS[v]|=1u<<(a+b);
#ifdef IT
  reftab();
  if(mode=="selftest"){ long long bad=0,quads=0; for(int a=0;a<N;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++){ B q; planeOn(a,b,c,q); for(int t=0;t<N;t++) if(t!=a&&t!=b&&t!=c){ bool D=bad4(a,b,c,t); bad+=D!=has(q,t); quads+=D&&t<c; } }
    printf("selftest n=%d, no isosceles trapezium: bad quadruples %lld, mismatches %lld\n",n,quads,bad); return bad!=0; }
#endif
  if(mode=="selftest"){ long long mxd=0,bad=0,zero=0; for(int a=0;a<N;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++){ B q; planeOn(a,b,c,q); int A,Q,C,E; plane(PX[a],PY[a],PZ[a],PX[b],PY[b],PZ[b],PX[c],PY[c],PZ[c],A,Q,C,E); for(int t=0;t<N;t++){ long long D=det4(a,b,c,t); mxd=max(mxd,llabs(D)); bad+=(D==0)!=has(q,t); zero+=D==0&&t<c; } for(int i=0;i<W;i++) bad+=block_plain(GX+64*i,GY+64*i,GZ+64*i,A,Q,C,E)!=q.w[i]; }
    printf("selftest n=%d: largest determinant %lld (must be < 65536), quadruples on a circle or line %lld, mismatches %lld\n",n,mxd,zero,bad); return bad!=0||mxd>=65536; }
  // cell orbits. The order affects speed only.
  vector<long long> key2(N,0); vector<vector<int>> orb; { vector<char> seen(N,0); vector<pair<long long,vector<int>>> t; for(int z=0;z<N;z++) if(!seen[z]){ vector<int> o; for(int g=0;g<8;g++){ int y=act(g,z); if(!seen[y]){ seen[y]=1; o.push_back(y); } }
      set<vector<u64>> rich; B q; for(int a=0;a<N;a++) for(int b=0;b<a;b++) if(a!=z&&b!=z){ planeOn(z,a,b,q); if(pc(q)>=RICH){ for(int i=N;i<64*W;i++) clr(q,i); rich.insert(vector<u64>(q.w,q.w+W)); } } for(int y:o) key2[y]=rich.size();
      long long X=2*PX[z]-n+1,Y=2*PY[z]-n+1,ce=X*X+Y*Y; long long key=ORD1==0?ce:ORD1==1?-ce:ORD1==2?(long long)rich.size():-(long long)rich.size(); t.push_back({key,o}); } sort(t.begin(),t.end()); for(auto&a:t) orb.push_back(a.second); }
  vector<St> C; vector<pair<int,int>> name; { vector<char> ex(N,0); for(size_t i=0;i<orb.size();i++){ int x0=orb[i][0]; vector<int> stab; for(int g=0;g<8;g++) if(act(g,x0)==x0) stab.push_back(g); vector<char> seen=ex; seen[x0]=1; vector<pair<long long,vector<int>>> t;
      for(int z=0;z<N;z++) if(!seen[z]){ vector<int> o; for(int g:stab){ int y=act(g,z); if(!seen[y]){ seen[y]=1; o.push_back(y); } } long long k=ORD2==0?key2[z]:ORD2==1?-key2[z]:0; t.push_back({k,o}); } sort(t.begin(),t.end());
      St s; memset(&s,0,sizeof s); for(int q=0;q<N;q++) if(!ex[q]) s.F.w[q>>6]|=1ULL<<(q&63); St a; add(s,x0,a); for(size_t j=0;j<t.size();j++){ St b; add(a,t[j].second[0],b); int d,l,k; bool cl; bool live=choose(linesS(b),b.p,b.m,d,l,k,cl); if(mode=="cases"){ printf("%s %d contains %d %d avoids",live?"LIVE":"DEAD",live?(int)C.size():-1,x0,t[j].second[0]); for(int q=0;q<N;q++) if(ex[q]) printf(" %d",q); for(size_t r=0;r<j;r++) for(int q:t[r].second) printf(" %d",q); puts(""); }
        if(live){ C.push_back(b); name.push_back({(int)i,(int)j}); } for(int z:t[j].second) clr(a.F,z); }
      for(int z:orb[i]) ex[z]=1; if(BUG==3&&i==0) ex[orb[2][0]]=1; } }
  if(mode=="cases") return 0;
  int K=C.size();
  if(mode=="est"||mode=="list"){ double secs=atof(argv[3]); vector<double> s1(K,0),s2(K,0); vector<long long> k(K,0); auto pr=[&](int i){ double t=knuth(C[i]); s1[i]+=t; s2[i]+=t*t; k[i]++; }; for(int i=0;i<K;i++) for(int r=0;r<40;r++) pr(i);
    while(now()<secs){ vector<double> p(K); double tot=0; for(int i=0;i<K;i++){ double m=s1[i]/k[i]; p[i]=sqrt(max(0.0,s2[i]/k[i]-m*m))+0.05*m; tot+=p[i]; } for(int r=0;r<20000&&now()<secs;r++){ double u=tot*(rnd()/4294967296.0); int i=0; while(i+1<K&&u>p[i]) u-=p[i++]; pr(i); } }
    double S=0,V=0; vector<pair<double,int>> o; for(int i=0;i<K;i++){ double m=s1[i]/k[i]; S+=m; V+=(s2[i]/k[i]-m*m)/k[i]; o.push_back({-m,i}); } sort(o.begin(),o.end()); if(mode=="list") for(auto&q:o) printf("%d %.4g\n",q.second,-q.first); fprintf(mode=="list"?stderr:stdout,"n=%d target=%d live cases=%d estimated nodes=%.4g +- %.2g (largest case %.3g)\n",n,target,K,S,sqrt(V),K?-o[0].first:0.0); return 0; }
  auto one=[&](int i){ long long n0=nodes,f0=found; double t=now(); St s=C[i]; recS(s); printf("case %d orbits %d %d found %lld nodes %lld secs %.1f done\n",i,name[i].first,name[i].second,found-f0,nodes-n0,now()-t); };
  if(mode=="case"){ for(int a=3;a<argc;a++){ int i=atoi(argv[a]); if(i<0||i>=K){ puts("no such case"); return 1; } one(i); } return 0; }
  if(mode=="part"){ if(argc<6) return 1; int i=atoi(argv[3]); spR=atoi(argv[4]); spM=atoi(argv[5]); if(i<0||i>=K||spM<1||spR<0||spR>=spM){ puts("no such part"); return 1; } St s=C[i]; double t=now(); recS(s); printf("part %d %d/%d orbits %d %d found %lld nodes %lld secs %.1f done\n",i,spR,spM,name[i].first,name[i].second,found,nodes,now()-t); return 0; }
  if(mode=="plant"){ ifstream in(argv[3]); string L; while(getline(in,L)){ istringstream is(L); int i,z; if(!(is>>i)) continue; if(i<0||i>=K){ puts("no such case"); return 1; } St s=C[i]; B al; memset(&al,0,sizeof al); while(is>>z&&z>=0) al.w[z>>6]|=1ULL<<(z&63);
#ifdef EXEMPT
    
#ifdef IT
    exq.clear(); { array<int,4> w; while(is>>w[0]>>w[1]>>w[2]>>w[3]) exq.push_back(w); }   // with -DIT: whole quadruples
#else
    exw.clear(); { array<int,3> w; while(is>>w[0]>>w[1]>>w[2]) exw.push_back(w); }   // after a -1: witness triples of the exempt shapes
#endif
#endif
    for(int w=0;w<W;w++) s.F.w[w]&=al.w[w]; long long n0=nodes,f0=found; recS(s); printf("plant case %d found %lld nodes %lld\n",i,found-f0,nodes-n0); } return 0; }
  int sh=atoi(argv[3]),ns=atoi(argv[4]); keep=mode=="count"; for(int i=0;i<K;i++) if(i%ns==sh) one(i);
  if(keep) for(auto&c:canon){ printf("CANON"); for(int z:c) printf(" %d",z); puts(""); }
  printf("SHARD %d/%d n=%d target=%d cases=%d found=%lld nodes=%lld grid_nodes=%lld secs=%.1f COMPLETE\n",sh,ns,n,target,K,found,nodes,nodesG,now());
}
