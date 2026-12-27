/* q4.c - second, independent program for the same question: can T points of the n x n grid be chosen with no four on a common circle or line?
   Shares no code with p1/c4.cpp and works differently:
   - Shapes. Every circle and line with at least 4 grid points is found from its centre (perpendicular bisectors, exact integers) or its direction.
     sh[p][q][r] is the number of the shape through three cells, 0 if it holds only these three.
   - State. For each of the 2n lines (rows, then columns) a mask of the cells that are chosen or still possible, and a mask of the chosen ones.
   - Search. Take one row or column, run through every possible content of it (0 to 3 points), close it, go on. Line: the one with fewest contents.
   - Bound. If a line can hold up to cap points, let n1, n2, n3 = number of rows with cap >= 1, 2, 3. A set with r points in a row uses C(r,2) values
     y1+y2, and no value can be used twice (two pairs with equal value lie on a circle or line). With P = number of values that can occur at all,
     total <= n1 + max(u+v), u <= n2, v <= n3, u+2v <= P. The same for columns.
   - Symmetry. Repeated for as long as a symmetry is left: take the cell orbits of the group in a fixed order; the set contains the first cell of the
     first orbit it meets (after a symmetry) and nothing of the earlier ones; go on with the symmetries that fix this cell.
   BUILD  cc -O3 -mcpu=native -DN=11 -o q4_n11 q4.c        with -DIT: no four on a line, no isosceles trapezium (A399894). Then sh/mask give the cells that
          three cells forbid: the rest of their line, or up to three cells d such that two of the pairs have the same perpendicular bisector.
   USE    ./q4 T R M      work share R of M: subtrees below CUT closed lines (2 unless built with -DCUT=...) are numbered in search order, share R takes the numbers = R mod M.
                          The line "share" gives: subtrees numbered (equal in all shares), subtrees done, sets found, steps, seconds.
          ./q4 T plant FILE   hidden-set test, one per line: the allowed cells, then -1 and triples of cells whose circle or line is made harmless
          ./q4 T quads        with -DIT: number of bad quadruples in the table
          ./q4 T R M sets also prints every set found as "set c1 c2 ..." with cell = n*row + column */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#ifndef N
#define N 11
#endif
#ifndef ERR            /* -DERR=1..3: deliberate errors for testing the tests */
#define ERR 0
#endif
#ifndef CUT            /* subtrees below CUT closed lines are the units that are shared out */
#define CUT 2
#endif
#define Q (N*N)
#define LN 24          /* 12 rows + 12 columns */
#ifdef IT
#define MAXSH 600000
typedef uint32_t Id;
#else
#define MAXSH 60000    /* n = 11 has 21079 shapes; must stay below 65536 */
typedef uint16_t Id;
#endif
typedef struct { uint16_t may[LN], in[LN]; uint32_t closed; int m; uint8_t pt[40]; } State;
static Id sh[Q][Q][Q]; static uint16_t mask[MAXSH][LN]; static int nsh=1, T; static uint32_t twosum[1<<N]; static long opt[N+1][4];
static uint16_t allow[LN];            /* hidden-set test only: cells that may be used; otherwise everything */
static long R, M, numbered, done, found, steps; static int show; static int g[8][Q];

static int64_t sq(int64_t a){ return a*a; }
static int shape(int a,int b,int c,int*out){       /* all grid cells on the line or circle through a, b, c */
  int64_t ax=a/N,ay=a%N,bx=b/N,by=b%N,cx=c/N,cy=c%N, d=2*((bx-ax)*(cy-ay)-(by-ay)*(cx-ax)); int k=0;
  if(d==0){ for(int z=0;z<Q;z++) if((bx-ax)*(z%N-ay)==(by-ay)*(z/N-ax)) out[k++]=z; return k; }
  int64_t e=bx*bx+by*by-ax*ax-ay*ay, f=cx*cx+cy*cy-ax*ax-ay*ay;                   /* 2(b-a).u = e, 2(c-a).u = f; centre u = (ux/d, uy/d) */
  int64_t ux=e*(cy-ay)-f*(by-ay), uy=f*(bx-ax)-e*(cx-ax), rr=sq(ax*d-ux)+sq(ay*d-uy);
  for(int z=0;z<Q;z++) if(sq((z/N)*d-ux)+sq((z%N)*d-uy)==rr) out[k++]=z;
  return k; }
#ifdef IT
static void put(int id,int z){ mask[id][z/N]|=1u<<(z%N); mask[id][12+z%N]|=1u<<(z/N); }
static int gcd(int a,int b){ return b?gcd(b,a%b):a; }
static int cls[Q][Q], ncls, key[Q*Q][3]; static int16_t partner[Q*Q][Q];   /* class of a pair = its perpendicular bisector ux + vy = w, reduced; partner[class][c] = d if c, d is in it */
static void rule(void){ static int memo[Q+1][Q+1][Q+1];
  for(int a=0;a<Q;a++) for(int b=a+1;b<Q;b++){ int u=2*(b/N-a/N),v=2*(b%N-a%N),w=(b/N)*(b/N)+(b%N)*(b%N)-(a/N)*(a/N)-(a%N)*(a%N); int f=gcd(gcd(abs(u),abs(v)),abs(w)); if(u<0||(u==0&&v<0)) f=-f; u/=f; v/=f; w/=f;
    int c=0; while(c<ncls&&(key[c][0]!=u||key[c][1]!=v||key[c][2]!=w)) c++; if(c==ncls){ key[c][0]=u; key[c][1]=v; key[c][2]=w; for(int z=0;z<Q;z++) partner[c][z]=-1; ncls++; } cls[a][b]=cls[b][a]=c; partner[c][a]=b; partner[c][b]=a; }
  for(int a=0;a<Q;a++) for(int b=a+1;b<Q;b++) for(int c=b+1;c<Q;c++){ if((b/N-a/N)*(c%N-a%N)==(b%N-a%N)*(c/N-a/N)) continue;      /* triples on a line are done in tables() */
    int d[3]={partner[cls[a][b]][c],partner[cls[a][c]][b],partner[cls[b][c]][a]}; for(int i=0;i<2;i++) for(int j=0;j<2;j++) if(d[j]>d[j+1]){ int t=d[j]; d[j]=d[j+1]; d[j+1]=t; }
    if(d[2]<0) continue; int*m=&memo[d[0]+1][d[1]+1][d[2]+1]; if(!*m){ if(nsh>=MAXSH){ puts("too many shapes"); exit(2); } *m=nsh++; for(int i=0;i<3;i++) if(d[i]>=0) put(*m,d[i]); }
    int id=*m; if(ERR==1&&id%50==7) id=0; sh[a][b][c]=sh[a][c][b]=sh[b][a][c]=sh[b][c][a]=sh[c][a][b]=sh[c][b][a]=id; } }
#endif
static void tables(void){ static uint8_t doneT[Q][Q][Q]; int o[Q];
  for(int a=0;a<Q;a++) for(int b=a+1;b<Q;b++) for(int c=b+1;c<Q;c++) if(!doneT[a][b][c]){
#ifdef IT
    if((b/N-a/N)*(c%N-a%N)!=(b%N-a%N)*(c/N-a/N)) continue;
#endif
    int k=shape(a,b,c,o), id=0;
    if(k>=4){ if(nsh>=MAXSH){ puts("too many shapes"); exit(2); } id=nsh++; for(int i=0;i<k;i++){ mask[id][o[i]/N]|=1u<<(o[i]%N); mask[id][12+o[i]%N]|=1u<<(o[i]/N); } if(ERR==1&&k==4&&id%50==7) id=0; }
    for(int i=0;i<k;i++) for(int j=0;j<k;j++) for(int l=0;l<k;l++) if(i!=j&&j!=l&&i!=l){ sh[o[i]][o[j]][o[l]]=id; doneT[o[i]][o[j]][o[l]]=1; } }
#ifdef IT
  rule();
#endif
  for(int v=1;v<1<<N;v++){ int lo=__builtin_ctz(v); int rest=v&(v-1); twosum[v]=twosum[rest]|((uint32_t)rest<<lo); }
  for(int f=0;f<=N;f++){ opt[f][0]=1; opt[f][1]=f; opt[f][2]=f*(f-1)/2; opt[f][3]=(long)f*(f-1)*(f-2)/6; }
  for(int z=0;z<Q;z++){ int x=z/N,y=z%N; for(int k=0;k<4;k++){ g[k][z]=x*N+y; g[4+k][z]=x*N+(N-1-y); int t=x; x=y; y=N-1-t; } } }

static void take(State*s,int p){                    /* add cell p: everything on a shape with p and two chosen cells becomes impossible */
  uint16_t gone[LN]; memset(gone,0,sizeof gone);
  for(int i=1;i<s->m;i++){ const Id*row=sh[p][s->pt[i]]; for(int j=0;j<i;j++){ const uint16_t*k=mask[row[s->pt[j]]]; for(int l=0;l<LN;l++) gone[l]|=k[l]; } }
  s->in[p/N]|=1u<<(p%N); s->in[12+p%N]|=1u<<(p/N); for(int l=0;l<LN;l++) s->may[l]=(s->may[l]&~gone[l])|s->in[l]; s->pt[s->m++]=p; }
static void drop(State*s,int p){ s->may[p/N]&=~(1u<<(p%N)); s->may[12+p%N]&=~(1u<<(p/N)); }

static inline int most(int n1,int n2,int n3,int P){ int u=n2<P?n2:P, v=(P-u)/2; return n1+u+(v<n3?v:n3); }   /* using a pair value for a second point is never worse than for a third */
typedef struct { int n1,n2,n3,P; } Side;
static inline int side(const uint16_t*may,Side*o){ int n1=0,n2=0,n3=0; uint32_t v=0; for(int l=0;l<N;l++){ int c=__builtin_popcount(may[l]); n1+=c>0; n2+=c>1; n3+=c>2; v|=twosum[may[l]]; } o->n1=n1; o->n2=n2; o->n3=n3; o->P=__builtin_popcount(v)-(ERR==2); return most(n1,n2,n3,o->P); }
static inline int open_(const State*s,Side o[2]){ return side(s->may,o)>=T && side(s->may+12,o+1)>=T; }

static void go(State*s,int depth);
static void fill(const State*s,int l,int from,int depth){                 /* line l already has some points; next one at position >= from, or close it */
  Side o[2]; State t=*s; uint16_t rest=s->may[l]&~s->in[l]; for(uint16_t b=rest;b;b&=b-1){ int y=__builtin_ctz(b); drop(&t,l<12?l*N+y:y*N+l-12); }
  t.closed|=1u<<l; if(open_(&t,o)) go(&t,depth+1);
  if(__builtin_popcount(s->in[l])>=3) return;
  t=*s; for(uint16_t b=rest;b;b&=b-1){ int y=__builtin_ctz(b); if(y<from) continue; int p=l<12?l*N+y:y*N+l-12; State u=t; take(&u,p); steps++; if(open_(&u,o)) fill(&u,l,y+1,depth); drop(&t,p); if(!open_(&t,o)) return; } }
static void go(State*s,int depth){
  if(depth==CUT){ if(numbered++%M!=R) return; done++; }
  Side o[2]; if(!open_(s,o)) return; long bestv=-1; int best=-1;
  for(int l=0;l<LN;l++){ int d=l>=12; if(l-12*d>=N||s->closed>>l&1) continue; int c=__builtin_popcount(s->in[l]), cap=__builtin_popcount(s->may[l]), f=cap-c; if(f==0){ s->closed|=1u<<l; continue; }
    long v=0; int top=cap<3?cap:3; for(int r=top;r>=c;r--){ if(r<top&&most(o[d].n1-(r<1),o[d].n2-(cap>=2&&r<2),o[d].n3-(cap>=3&&r<3),o[d].P)<T) break; v+=opt[f][r-c]; } if(best<0||v<bestv){ best=l; bestv=v; } }
  if(best<0){ if(s->m>=T){ if(depth<CUT&&R!=0) return; found++; if(show){ printf("set"); for(int i=0;i<s->m;i++) printf(" %d",s->pt[i]); puts(""); } } return; }
  fill(s,best,0,depth); }

/* order in which orbits are tried at each symmetry level: cells near the centre first; ties by cell number */
static int cmpc(const void*a,const void*b){ int p=*(const int*)a,q=*(const int*)b,dp=(2*(p/N)-N+1)*(2*(p/N)-N+1)+(2*(p%N)-N+1)*(2*(p%N)-N+1),dq=(2*(q/N)-N+1)*(2*(q/N)-N+1)+(2*(q%N)-N+1)*(2*(q%N)-N+1); return dp!=dq?dp-dq:p-q; }
static int ord[Q]; static long cases;
static void split(State s,const int*G,int k){ if(k==1){ cases++; Side o[2]; for(int l=0;l<LN;l++){ if(s.in[l]&~allow[l]) return; s.may[l]&=allow[l]; } if(open_(&s,o)) go(&s,0); return; }
  for(int i=0;i<Q;i++){ int p=ord[i]; if(!(s.may[p/N]>>(p%N)&1)||(s.in[p/N]>>(p%N)&1)) continue;
    int H[8],h=0; for(int j=0;j<k;j++) if(g[G[j]][p]==p) H[h++]=G[j];
    State t=s; take(&t,p); split(t,H,h); for(int j=0;j<k;j++) drop(&s,g[G[j]][p]); if(ERR==3&&k==8&&i==0) drop(&s,ord[30]); }
  if(s.m>=T) { puts("set smaller than the symmetry levels"); exit(2); } }

#ifdef IT
static void harmless(const int*w){ for(int i=0;i<4;i++) for(int j=0;j<4;j++) for(int l=0;l<4;l++) if(i!=j&&j!=l&&i!=l){ int d=w[6-i-j-l]; Id*e=&sh[w[i]][w[j]][w[l]]; if(nsh>=MAXSH){ puts("too many shapes"); exit(2); } memcpy(mask[nsh],mask[*e],sizeof mask[0]); mask[nsh][d/N]&=~(1u<<(d%N)); mask[nsh][12+d%N]&=~(1u<<(d/N)); *e=nsh++; } }
#else
static void harmless(int a,int b,int c){ int o[Q],k=shape(a,b,c,o); for(int i=0;i<k;i++) for(int j=0;j<k;j++) for(int l=0;l<k;l++) if(i!=j&&j!=l&&i!=l) sh[o[i]][o[j]][o[l]]=0; }
#endif
static int plant(const char*file,const State*s0){ FILE*f=fopen(file,"r"); char*buf=malloc(1<<16); if(!f) return 1; int G[8]={0,1,2,3,4,5,6,7}; R=0; M=1; show=1;
  while(fgets(buf,1<<16,f)){ memset(allow,0,sizeof allow); char*p=buf,*e; int w[600],k=0,ex=0; for(long v;v=strtol(p,&e,10),e!=p;p=e){ if(v<0) ex=1; else if(ex) w[k++]=v; else { allow[v/N]|=1u<<(v%N); allow[12+v%N]|=1u<<(v/N); } }
    static Id save[Q][Q][Q]; if(k) memcpy(save,sh,sizeof sh);
#ifdef IT
    int nsh0=nsh; for(int i=0;i+3<k;i+=4) harmless(w+i);         /* whole quadruples are switched off, not circles */
#else
    for(int i=0;i+2<k;i+=3) harmless(w[i],w[i+1],w[i+2]);
#endif
    long f0=found,s1=steps; numbered=0; split(*s0,G,8); printf("plant found %ld steps %ld\n",found-f0,steps-s1); if(k) memcpy(sh,save,sizeof sh);
#ifdef IT
    nsh=nsh0;
#endif
  }
  fclose(f); return 0; }

int main(int argc,char**argv){
#ifdef IT
  if(argc==3&&!strcmp(argv[2],"quads")){ tables(); long k=0; for(int a=0;a<Q;a++) for(int b=a+1;b<Q;b++) for(int c=b+1;c<Q;c++) for(int d=c+1;d<Q;d++) k+=mask[sh[a][b][c]][d/N]>>(d%N)&1; printf("n=%d bad quadruples %ld, entries %d\n",N,k,nsh-1); return 0; }
#endif
  if(argc<4){ puts("usage: q4 T R M [sets]"); return 1; } int pl=!strcmp(argv[2],"plant"); T=atoi(argv[1]); R=pl?0:atol(argv[2]); M=pl?1:atol(argv[3]); show=argc>4; memset(allow,255,sizeof allow); clock_t t0=clock(); if(N<4||N>12||T<8||M<1||R<0||R>=M) return 1;
  tables(); for(int z=0;z<Q;z++) ord[z]=z; qsort(ord,Q,sizeof(int),cmpc); State s; memset(&s,0,sizeof s); for(int z=0;z<Q;z++){ s.may[z/N]|=1u<<(z%N); s.may[12+z%N]|=1u<<(z/N); } if(pl) return plant(argv[3],&s); int G[8]={0,1,2,3,4,5,6,7};
  split(s,G,8); printf("share %ld/%ld n=%d T=%d shapes %d cases %ld subtrees %ld done %ld found %ld steps %ld secs %.1f end\n",R,M,N,T,nsh-1,cases,numbered,done,found,steps,(double)(clock()-t0)/CLOCKS_PER_SEC); return 0; }
