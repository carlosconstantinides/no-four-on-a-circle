// c4_plain.cpp - plain reference version of p1/c4.cpp: same search tree, bounds computed by simple loops. BUILD with -DAVAIL. Must visit the same number of nodes per case.
// c4.cpp - exhaustive search: does the n x n grid contain `target` points with no four on a common circle or line?   (OEIS A395821)
//
// METHOD (structure follows a7ref2.cpp, the search used for a(7) = 18 of A280537)
//  * Lift (x,y) to (x, y, x*x+y*y). Four grid points lie on a common circle or line exactly when their lifts lie on one plane.
//    Adding a point therefore blocks every cell on a plane through it and two earlier points.
//  * Row bound (Thiele). A row holds at most 3 points. Two horizontal pairs with the same midpoint abscissa lie on a circle or a line, so all
//    horizontal pairs have different y1+y2, which takes only 2n-3 values. Hence sum over rows of C(r,2) <= 2n-3. The same holds for columns.
//    From the points already placed and the free cells left in each row this gives the largest total still reachable (function mx).
//  * We branch on the row or column with the fewest choices. A line may be closed (get no further point) only if the bound still allows it.
//  * Symmetry (8 symmetries of the square), two levels, as in a7ref2: a set is moved so that it contains the representative of the first cell
//    orbit it meets and avoids all earlier orbits; then the same with the stabiliser of that representative. Each pair of choices is one CASE.
//  * Endgame: once at most 64 cells are free they are relabelled and blocked sets become single 64-bit words.
//
// BUILD   clang++ -O3 -mcpu=native -std=c++17 -DNN=11 -o c4_n11 c4.cpp
// USE     ./c4 T selftest              exhaustive check of the 16-bit plane test against exact integers
//         ./c4 T est SECS              unbiased estimate of the number of nodes (Knuth sampling)
//         ./c4 T list SECS             live cases with estimated size, largest first
//         ./c4 T case I [I ...]        run these cases to the end, one result line each
//         ./c4 T run SHARD NSHARDS     run cases I with I % NSHARDS == SHARD
//         ./c4 T count SHARD NSHARDS   like run, and print canonical forms of all sets found
//         ./c4 T cases x               print every case: the two cells it contains and the cells it avoids (cell = x*n + y)
//         ./c4 T plant FILE            hidden-set test, one test per line: case number, then the allowed cells. Prints the sets found.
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
#ifndef SCL
#define SCL 6
#endif
#ifdef IT
static const int RICH=1;
#else
static const int RICH=4;
#endif
static const int n=NN, N=n*n, W=(N+63)/64, BUD=2*n-3, MAXP=3*n+2;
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
#ifdef IT         // -DIT: the sister problem A399894. Four cells are bad if they lie on a line, or if two disjoint pairs of them have the same perpendicular bisector.
static inline bool samebis(int a,int b,int c,int d){ int ux=PX[b]-PX[a],uy=PY[b]-PY[a],vx=PX[d]-PX[c],vy=PY[d]-PY[c]; return ux*vy==uy*vx && ux*(PX[a]+PX[b]-PX[c]-PX[d])+uy*(PY[a]+PY[b]-PY[c]-PY[d])==0; }
static inline bool line3(int a,int b,int c){ return (PX[b]-PX[a])*(PY[c]-PY[a])==(PY[b]-PY[a])*(PX[c]-PX[a]); }
static inline bool bad4(int a,int b,int c,int d){ return (line3(a,b,c)&&line3(a,b,d))||samebis(a,b,c,d)||samebis(a,c,b,d)||samebis(a,d,b,c); }
#endif
static inline void plane(int px,int py,int pz,int ax,int ay,int az,int bx,int by,int bz,int&A,int&B,int&C,int&E){
  int u0=ax-px,u1=ay-py,u2=az-pz,v0=bx-px,v1=by-py,v2=bz-pz; A=u1*v2-u2*v1; B=u2*v0-u0*v2; C=u0*v1-u1*v0; E=A*px+B*py+C*pz; }


static bool FX[N],CX[N];   // free / chosen, global cells
static int availR(int d,const int8_t*c){ bool used[4*n]={0},ok[4*n]={0}; 
  for(int l=0;l<n;l++){ int ys[n],k=0; bool ch[n]; for(int y=0;y<n;y++){ int z=d==0?l*n+y:y*n+l; if(CX[z]||(FX[z]&&c[l]<3)){ ys[k]=y; ch[k++]=CX[z]; } } for(int i=0;i<k;i++)for(int j=0;j<i;j++){ if(ch[i]&&ch[j]) used[ys[i]+ys[j]]=1; else ok[ys[i]+ys[j]]=1; } }
  int r=0; for(int s=0;s<4*n;s++) r+=ok[s]&&!used[s]; return r; }
static bool diagOK(int m){ for(int d=0;d<2;d++){ int c[2*n]={0},f[2*n]={0}; bool used[8*n]={0},ok[8*n]={0};
    for(int z=0;z<N;z++){ int x=PX[z],y=PY[z],g=d==0?x-y+n-1:x+y; if(CX[z]) c[g]++; } for(int z=0;z<N;z++) if(FX[z]){ int x=PX[z],y=PY[z],g=d==0?x-y+n-1:x+y; if(c[g]<3) f[g]++; }
    for(int a=0;a<N;a++) if(CX[a]||FX[a]) for(int e=1;PX[a]+e<n;e++){ int x=PX[a]+e,y=d==0?PY[a]+e:PY[a]-e; if(y<0||y>=n) break; int b=x*n+y; if(!(CX[b]||FX[b])) continue; int s=d==0?PX[a]+PY[a]+x+y:PX[a]-PY[a]+x-y+2*n; if(CX[a]&&CX[b]) used[s]=1; else ok[s]=1; }
    int R=0; for(int s=0;s<8*n;s++) R+=ok[s]&&!used[s]; int a0=0,a1=0,a2=0; for(int g=0;g<2*n;g++){ int q=c[g],cap=q+f[g]; a0+=(q==0)&(cap>=1); a1+=(q<=1)&(cap>=2); a2+=(q<=2)&(cap>=3); } int s=a1<R?a1:R,t=(R-a1)>>1; if(t<0)t=0; if(t>a2)t=a2; if(a0+s+t<target-m) return false; } return true; }
static int RA[2];

// ---- largest number of points that can still be added, from the free cells per line and the pair budget R
// a0 = lines that can still get a first point (costs no pair), a1 = a second point (one pair), a2 = a third point (two pairs)
static inline int mx(int a0,int a1,int a2,int R){ int s=a1<R?a1:R, t=(R-a1)>>1; if(t<0) t=0; if(t>a2) t=a2; return a0+s+t; }
// ---- branching rule, shared by both stages. fr = free cells per line, c = points per line, m = points so far, us = pairs used. false = prune
static inline bool choose(const int fr[2][n],const int8_t c[2][n],int m,const int us[2],int&bd,int&bl,int&k,bool&closing){
  const int need=target-m; int best=INT_MAX; bd=-1;
#ifdef AVAIL
  for(int d=0;d<2;d++) RA[d]=availR(d,c[d]);
#endif
#ifdef DIAG
  if(!diagOK(m)) return false;
#endif

  for(int d=0;d<2;d++){ int a0=0,a1=0,a2=0; for(int l=0;l<n;l++){ int q=c[d][l],cap=q+fr[d][l]; a0+=(q==0)&(cap>=1); a1+=(q<=1)&(cap>=2); a2+=(q<=2)&(cap>=3); }
    int R=BUD-us[d]; 
#ifdef AVAIL
  R=min(R,RA[d]);
#endif
 if(R<0||mx(a0,a1,a2,R)<need) return false;
    int8_t mn[3][4]; memset(mn,-1,sizeof mn);            // mn[c][cap]: how many further points such a line must get at least
    for(int l=0;l<n;l++){ int f=fr[d][l]; if(!f) continue; int q=c[d][l],cap=min(3,q+f); int ad=mn[q][cap];
      if(ad<0){ for(ad=0;;ad++){ int t=q+ad; if(t>=cap) break; int b0=a0-(q==0&&cap>=1&&t<1),b1=a1-(q<=1&&cap>=2&&t<2),b2=a2-(q<=2&&cap>=3&&t<3); if(mx(b0,b1,b2,R)>=need) break; } mn[q][cap]=ad; }
      bool cl=ad==0; int ch=cl?f+1:f-ad+1, sc=cl?ch+SCL:ch; if(sc<best){ best=sc; bd=d; bl=l; k=cl?f:ch; closing=cl; } } }
  return true; }

// ---- full-grid stage
struct B{ u64 w[W]; }; static B line[2][n]; alignas(64) static int16_t GX[64*W],GY[64*W],GZ[64*W];
static inline void clr(B&F,int x){ F.w[x>>6]&=~(1ULL<<(x&63)); } static inline bool has(const B&F,int x){ return F.w[x>>6]>>(x&63)&1; }
static inline int pc(const B&F){ int s=0; for(int i=0;i<W;i++) s+=__builtin_popcountll(F.w[i]); return s; }
static inline int cntline(const B&F,int d,int l){ int s=0; for(int i=0;i<W;i++) s+=__builtin_popcountll(F.w[i]&line[d][l].w[i]); return s; }
#ifdef IT
static inline void planeOn(int p,int a,int b,B&out){ memset(&out,0,sizeof out); for(int z=0;z<N;z++) if(z==p||z==a||z==b?line3(p,a,b):bad4(p,a,b,z)) out.w[z>>6]|=1ULL<<(z&63); }
#else
static inline void planeOn(int p,int a,int b,B&out){ int A,Q,C,E; plane(PX[p],PY[p],PZ[p],PX[a],PY[a],PZ[a],PX[b],PY[b],PZ[b],A,Q,C,E); for(int i=0;i<W;i++) out.w[i]=block(GX+64*i,GY+64*i,GZ+64*i,A,Q,C,E); }
#endif
struct St{ B F; int8_t cnt[2][n]; int us[2]; int m; int S[MAXP]; };
static void add(const St&s,int p,St&t){ t.F=s.F; clr(t.F,p); for(int i=1;i<s.m;i++) for(int j=0;j<i;j++){ B q; planeOn(p,s.S[i],s.S[j],q); for(int w=0;w<W;w++) t.F.w[w]&=~q.w[w]; }
  memcpy(t.cnt,s.cnt,sizeof t.cnt); for(int d=0;d<2;d++) t.us[d]=s.us[d]+t.cnt[d][lineOf[d][p]]++; t.m=s.m+1; memcpy(t.S,s.S,sizeof(int)*s.m); t.S[s.m]=p; }

// ---- endgame stage, at most 64 free cells
struct CT{ int f,m0; alignas(64) int16_t X[64],Y[64],Z[64]; u64 L[2][n]; int sx[MAXP],sy[MAXP],sz[MAXP]; u64 A[64],haveA,T[64][64],haveT[64]; int id[64]; }; static CT ct;
#ifdef IT
static inline u64 pl(int px,int py,int,int ax,int ay,int,int bx,int by,int){ int p=px*n+py,a=ax*n+ay,b=bx*n+by; u64 o=0; for(int k=0;k<ct.f;k++){ int z=ct.id[k]; if(z!=p&&z!=a&&z!=b&&bad4(p,a,b,z)) o|=1ULL<<k; } return o; }
#else
static inline u64 pl(int px,int py,int pz,int ax,int ay,int az,int bx,int by,int bz){ int A,Q,C,E; plane(px,py,pz,ax,ay,az,bx,by,bz,A,Q,C,E); return block(ct.X,ct.Y,ct.Z,A,Q,C,E); }
#endif
static inline u64 getA(int x){ if(ct.haveA>>x&1) return ct.A[x]; u64 m=1ULL<<x; for(int i=1;i<ct.m0;i++) for(int j=0;j<i;j++) m|=pl(ct.X[x],ct.Y[x],ct.Z[x],ct.sx[i],ct.sy[i],ct.sz[i],ct.sx[j],ct.sy[j],ct.sz[j]); ct.haveA|=1ULL<<x; return ct.A[x]=m; }
static inline u64 getT(int x,int y){ if(x>y) swap(x,y); if(ct.haveT[x]>>y&1) return ct.T[x][y]; u64 m=0; for(int i=0;i<ct.m0;i++) m|=pl(ct.X[x],ct.Y[x],ct.Z[x],ct.X[y],ct.Y[y],ct.Z[y],ct.sx[i],ct.sy[i],ct.sz[i]); ct.haveT[x]|=1ULL<<y; return ct.T[x][y]=m; }
struct Fr{ u64 F; int8_t cnt[2][n]; int us[2]; }; static int xs[MAXP];
static inline void counts(const Fr&s,int fr[2][n]){ for(int d=0;d<2;d++) for(int l=0;l<n;l++) fr[d][l]=s.cnt[d][l]<3?__builtin_popcountll(s.F&ct.L[d][l]):0; }
static inline bool okC(const Fr&s,int m){ int fr[2][n]; counts(s,fr); for(int d=0;d<2;d++){ int a0=0,a1=0,a2=0; for(int l=0;l<n;l++){ int q=s.cnt[d][l],cap=q+fr[d][l]; a0+=(q==0)&(cap>=1); a1+=(q<=1)&(cap>=2); a2+=(q<=2)&(cap>=3); } if(mx(a0,a1,a2,BUD-s.us[d])<target-m) return false; } return true; }
static inline bool child(const Fr&s,int c,int j,Fr&t){ u64 F=s.F&~getA(c); for(int i=0;i<j;i++) F&=~getT(xs[i],c); t.F=F; memcpy(t.cnt,s.cnt,sizeof t.cnt); for(int d=0;d<2;d++) t.us[d]=s.us[d]+t.cnt[d][lineOf[d][ct.id[c]]]++;
  if(j>=2){ if(!okC(t,ct.m0+j+1)) return false; for(int i=1;i<j;i++) for(int h=0;h<i;h++) F&=~pl(ct.X[c],ct.Y[c],ct.Z[c],ct.X[xs[i]],ct.Y[xs[i]],ct.Z[xs[i]],ct.X[xs[h]],ct.Y[xs[h]],ct.Z[xs[h]]); t.F=F; } return true; }
static long long nodes=0,found=0,nodesG=0; static bool keep=false; static set<vector<int>> canon;
static int act(int g,int z){ int a=PX[z],b=PY[z]; if(g&4) swap(a,b); if(g&1) a=n-1-a; if(g&2) b=n-1-b; return a*n+b; }
static long long det4(int p,int q,int r,int t){ long long u0=PX[q]-PX[p],u1=PY[q]-PY[p],u2=PZ[q]-PZ[p],v0=PX[r]-PX[p],v1=PY[r]-PY[p],v2=PZ[r]-PZ[p],w0=PX[t]-PX[p],w1=PY[t]-PY[p],w2=PZ[t]-PZ[p]; return u0*(v1*w2-v2*w1)-u1*(v0*w2-v2*w0)+u2*(v0*w1-v1*w0); }
static void report(const vector<int>&S){ found++; for(size_t a=0;a<S.size();a++)for(size_t b=0;b<a;b++)for(size_t c=0;c<b;c++)for(size_t e=0;e<c;e++) if(
#ifdef IT
    bad4(S[a],S[b],S[c],S[e])
#else
    det4(S[a],S[b],S[c],S[e])==0
#endif
    ){ puts("BUG: reported set is not valid"); exit(1); }
  if(!keep){ printf("SET"); for(int z:S) printf(" (%d,%d)",PX[z],PY[z]); puts(""); return; }
  vector<int> best; for(int g=0;g<8;g++){ vector<int> t; for(int z:S) t.push_back(act(g,z)); sort(t.begin(),t.end()); if(best.empty()||t<best) best=t; } canon.insert(best); }
static void fillC(const Fr&s,int j){ memset(FX,0,sizeof FX); memset(CX,0,sizeof CX); for(u64 b=s.F;b;b&=b-1) FX[ct.id[__builtin_ctzll(b)]]=1; for(int i=0;i<ct.m0;i++) CX[ct.sx[i]*n+ct.sy[i]]=1; for(int i=0;i<j;i++) CX[ct.id[xs[i]]]=1; }
static void fillS(const St&s){ for(int z=0;z<N;z++) FX[z]=has(s.F,z); memset(CX,0,sizeof CX); for(int i=0;i<s.m;i++) CX[s.S[i]]=1; }
static void recC(Fr&s,int j){ nodes++; if(ct.m0+j>=target){ vector<int> v; for(int i=0;i<ct.m0;i++) v.push_back(ct.sx[i]*n+ct.sy[i]); for(int i=0;i<j;i++) v.push_back(ct.id[xs[i]]); report(v); return; }
  while(true){ int fr[2][n],d,l,k; bool cl; counts(s,fr); fillC(s,j); if(!choose(fr,s.cnt,ct.m0+j,s.us,d,l,k,cl)||d<0) return;
    for(int i=0;i<k;i++){ u64 q=s.F&ct.L[d][l]; if(!q) break; int c=__builtin_ctzll(q); Fr t; if(child(s,c,j,t)){ xs[j]=c; recC(t,j+1); } else nodes++; s.F&=~(1ULL<<c); } if(!cl) return; } }
static void enter(const St&s,Fr&r){ ct.f=0; ct.m0=s.m; memset(ct.L,0,sizeof ct.L); ct.haveA=0; r.F=0; for(int i=0;i<s.m;i++){ ct.sx[i]=PX[s.S[i]]; ct.sy[i]=PY[s.S[i]]; ct.sz[i]=PZ[s.S[i]]; }
  for(int w=0;w<W;w++) for(u64 b=s.F.w[w];b;b&=b-1){ int x=w*64+__builtin_ctzll(b),k=ct.f++; ct.id[k]=x; ct.X[k]=PX[x]; ct.Y[k]=PY[x]; ct.Z[k]=PZ[x]; for(int d=0;d<2;d++) ct.L[d][lineOf[d][x]]|=1ULL<<k; r.F|=1ULL<<k; }
  for(int k=ct.f;k<64;k++) ct.X[k]=ct.Y[k]=ct.Z[k]=0; memset(ct.haveT,0,sizeof ct.haveT); memcpy(r.cnt,s.cnt,sizeof r.cnt); r.us[0]=s.us[0]; r.us[1]=s.us[1]; }

static inline void countsS(const St&s,int fr[2][n]){ for(int d=0;d<2;d++) for(int l=0;l<n;l++) fr[d][l]=s.cnt[d][l]<3?cntline(s.F,d,l):0; }
static int firstS(const St&s,int d,int l){ for(int w=0;w<W;w++){ u64 q=s.F.w[w]&line[d][l].w[w]; if(q) return w*64+__builtin_ctzll(q); } return -1; }
static void recS(St&s){ if(s.m>=3&&s.m<target&&pc(s.F)<=64){ Fr r; enter(s,r); recC(r,0); return; } nodes++; nodesG++; if(s.m>=target){ report(vector<int>(s.S,s.S+s.m)); return; }
  while(true){ int fr[2][n],d,l,k; bool cl; countsS(s,fr); fillS(s); if(!choose(fr,s.cnt,s.m,s.us,d,l,k,cl)||d<0) return; St t; for(int i=0;i<k;i++){ int c=firstS(s,d,l); if(c<0) break; add(s,c,t); recS(t); clr(s.F,c); } if(!cl) return; } }

// ---- unbiased size estimate: follow one random branch, weight by the number of branches
static double knuth(St s){ double w=1,tot=0; while(!(s.m>=3&&pc(s.F)<=64)){ tot+=w; if(s.m>=target) return tot; int fr[2][n],d,l,k; bool cl; countsS(s,fr); fillS(s); if(!choose(fr,s.cnt,s.m,s.us,d,l,k,cl)||d<0) return tot; int c=k+cl,r=rnd()%c; w*=c; int ch=-1; for(int i=0;i<=min(r,k-1);i++){ ch=firstS(s,d,l); if(i<r) clr(s.F,ch); } if(r>=k){ tot-=w; continue; } St t; add(s,ch,t); s=t; }
  Fr f; enter(s,f); int j=0; while(true){ tot+=w; if(ct.m0+j>=target) return tot; int fr[2][n],d,l,k; bool cl; counts(f,fr); fillC(f,j); if(!choose(fr,f.cnt,ct.m0+j,f.us,d,l,k,cl)||d<0) return tot; int c=k+cl,r=rnd()%c; w*=c; int ch=-1; for(int i=0;i<=min(r,k-1);i++){ ch=__builtin_ctzll(f.F&ct.L[d][l]); if(i<r) f.F&=~(1ULL<<ch); } if(r>=k){ tot-=w; continue; } Fr t; if(!child(f,ch,j,t)) return tot+w; xs[j++]=ch; f=t; } }

int main(int argc,char**argv){
  string mode=argc>2?argv[2]:""; if(argc<3||(mode!="selftest"&&argc<4)||((mode=="run"||mode=="count")&&argc<5)){ puts("see the header of c4.cpp"); return 1; }
  target=atoi(argv[1]); if(target<4||target>3*n){ puts("bad target"); return 1; } setvbuf(stdout,0,_IOLBF,0); now();
  for(int i=0;i<64*W;i++) GX[i]=GY[i]=GZ[i]=0;            // padding cells are never free, so a hit there has no effect
  for(int i=0;i<N;i++){ PX[i]=i/n; PY[i]=i%n; PZ[i]=PX[i]*PX[i]+PY[i]*PY[i]; lineOf[0][i]=PX[i]; lineOf[1][i]=PY[i]; GX[i]=PX[i]; GY[i]=PY[i]; GZ[i]=PZ[i]; for(int d=0;d<2;d++) line[d][lineOf[d][i]].w[i>>6]|=1ULL<<(i&63); }
  if(mode=="selftest"){ long long mxd=0,bad=0,zero=0; for(int a=0;a<N;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++){ B q; planeOn(a,b,c,q); int A,Q,C,E; plane(PX[a],PY[a],PZ[a],PX[b],PY[b],PZ[b],PX[c],PY[c],PZ[c],A,Q,C,E); for(int t=0;t<N;t++){ long long D=det4(a,b,c,t); mxd=max(mxd,llabs(D)); bad+=(D==0)!=has(q,t); zero+=D==0&&t<c; } for(int i=0;i<W;i++) bad+=block_plain(GX+64*i,GY+64*i,GZ+64*i,A,Q,C,E)!=q.w[i]; }
    printf("selftest n=%d: largest determinant %lld (must be < 65536), quadruples on a circle or line %lld, mismatches %lld\n",n,mxd,zero,bad); return bad!=0||mxd>=65536; }
  // cell orbits. The order affects speed only.
  vector<long long> key2(N,0); vector<vector<int>> orb; { vector<char> seen(N,0); vector<pair<long long,vector<int>>> t; for(int z=0;z<N;z++) if(!seen[z]){ vector<int> o; for(int g=0;g<8;g++){ int y=act(g,z); if(!seen[y]){ seen[y]=1; o.push_back(y); } }
      set<vector<u64>> rich; B q; for(int a=0;a<N;a++) for(int b=0;b<a;b++) if(a!=z&&b!=z){ planeOn(z,a,b,q); if(pc(q)>=RICH){ for(int i=N;i<64*W;i++) clr(q,i); rich.insert(vector<u64>(q.w,q.w+W)); } } for(int y:o) key2[y]=rich.size();
      long long X=2*PX[z]-n+1,Y=2*PY[z]-n+1,ce=X*X+Y*Y; long long key=ORD1==0?ce:ORD1==1?-ce:ORD1==2?(long long)rich.size():-(long long)rich.size(); t.push_back({key,o}); } sort(t.begin(),t.end()); for(auto&a:t) orb.push_back(a.second); }
  vector<St> C; vector<pair<int,int>> name; { vector<char> ex(N,0); for(size_t i=0;i<orb.size();i++){ int x0=orb[i][0]; vector<int> stab; for(int g=0;g<8;g++) if(act(g,x0)==x0) stab.push_back(g); vector<char> seen=ex; seen[x0]=1; vector<pair<long long,vector<int>>> t;
      for(int z=0;z<N;z++) if(!seen[z]){ vector<int> o; for(int g:stab){ int y=act(g,z); if(!seen[y]){ seen[y]=1; o.push_back(y); } } long long k=ORD2==0?key2[z]:ORD2==1?-key2[z]:0; t.push_back({k,o}); } sort(t.begin(),t.end());
      St s; memset(&s,0,sizeof s); for(int q=0;q<N;q++) if(!ex[q]) s.F.w[q>>6]|=1ULL<<(q&63); St a; add(s,x0,a); for(size_t j=0;j<t.size();j++){ St b; add(a,t[j].second[0],b); int fr[2][n],d,l,k; bool cl; countsS(b,fr); fillS(b); bool live=choose(fr,b.cnt,b.m,b.us,d,l,k,cl); if(mode=="cases"){ printf("%s %d contains %d %d avoids",live?"LIVE":"DEAD",live?(int)C.size():-1,x0,t[j].second[0]); for(int q=0;q<N;q++) if(ex[q]) printf(" %d",q); for(size_t r=0;r<j;r++) for(int q:t[r].second) printf(" %d",q); puts(""); }
        if(live){ C.push_back(b); name.push_back({(int)i,(int)j}); } for(int z:t[j].second) clr(a.F,z); }
      for(int z:orb[i]) ex[z]=1; } }
  if(mode=="cases") return 0;
  int K=C.size();
  if(mode=="est"||mode=="list"){ double secs=atof(argv[3]); vector<double> s1(K,0),s2(K,0); vector<long long> k(K,0); auto pr=[&](int i){ double t=knuth(C[i]); s1[i]+=t; s2[i]+=t*t; k[i]++; }; for(int i=0;i<K;i++) for(int r=0;r<40;r++) pr(i);
    while(now()<secs){ vector<double> p(K); double tot=0; for(int i=0;i<K;i++){ double m=s1[i]/k[i]; p[i]=sqrt(max(0.0,s2[i]/k[i]-m*m))+0.05*m; tot+=p[i]; } for(int r=0;r<20000&&now()<secs;r++){ double u=tot*(rnd()/4294967296.0); int i=0; while(i+1<K&&u>p[i]) u-=p[i++]; pr(i); } }
    double S=0,V=0; vector<pair<double,int>> o; for(int i=0;i<K;i++){ double m=s1[i]/k[i]; S+=m; V+=(s2[i]/k[i]-m*m)/k[i]; o.push_back({-m,i}); } sort(o.begin(),o.end()); if(mode=="list") for(auto&q:o) printf("%d %.4g\n",q.second,-q.first); fprintf(mode=="list"?stderr:stdout,"n=%d target=%d live cases=%d estimated nodes=%.4g +- %.2g (largest case %.3g)\n",n,target,K,S,sqrt(V),K?-o[0].first:0.0); return 0; }
  auto one=[&](int i){ long long n0=nodes,f0=found; double t=now(); St s=C[i]; recS(s); printf("case %d orbits %d %d found %lld nodes %lld secs %.1f done\n",i,name[i].first,name[i].second,found-f0,nodes-n0,now()-t); };
  if(mode=="case"){ for(int a=3;a<argc;a++){ int i=atoi(argv[a]); if(i<0||i>=K){ puts("no such case"); return 1; } one(i); } return 0; }
  if(mode=="plant"){ ifstream in(argv[3]); string L; while(getline(in,L)){ istringstream is(L); int i,z; if(!(is>>i)) continue; if(i<0||i>=K){ puts("no such case"); return 1; } St s=C[i]; B al; memset(&al,0,sizeof al); while(is>>z) al.w[z>>6]|=1ULL<<(z&63); for(int w=0;w<W;w++) s.F.w[w]&=al.w[w]; long long n0=nodes,f0=found; recS(s); printf("plant case %d found %lld nodes %lld\n",i,found-f0,nodes-n0); } return 0; }
  int sh=atoi(argv[3]),ns=atoi(argv[4]); keep=mode=="count"; for(int i=0;i<K;i++) if(i%ns==sh) one(i);
  if(keep) for(auto&c:canon){ printf("CANON"); for(int z:c) printf(" %d",z); puts(""); }
  printf("SHARD %d/%d n=%d target=%d cases=%d found=%lld nodes=%lld grid_nodes=%lld secs=%.1f COMPLETE\n",sh,ns,n,target,K,found,nodes,nodesG,now());
}
