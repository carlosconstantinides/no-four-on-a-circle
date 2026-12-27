// near_it.cpp - annealing for T-point sets with few or no bad quadruples of the second problem (four on a line, or an isosceles trapezium or rectangle).
// usage: near_it N T MAXBAD WANT SECS SEED [T0 T1 STEPS AXISWEIGHT]. Prints sets with at most MAXBAD bad quadruples, none of them in one row or column or
// symmetric to a vertical or horizontal axis (the pair bound rightly excludes those): material for the hidden-set test.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std; static int n,T,C; static vector<short> M; static vector<int> S; static vector<char> in; static int AX=20;   // M[p*C*C+a*C+b]: mirror image of p in the bisector of a, b; -1 none
static inline int X(int p){return p/n;} static inline int Y(int p){return p%n;}
static bool col(int a,int b,int c){ return (X(b)-X(a))*(Y(c)-Y(a))==(Y(b)-Y(a))*(X(c)-X(a)); }
// weighted number of bad quadruples through p and three points of S (p itself not in S)
static int cost(int p,int&plain){ int w=0; plain=0; for(int i=0;i<T;i++) if(S[i]!=p) for(int j=0;j<i;j++) if(S[j]!=p){ int a=S[i],b=S[j],q=M[(size_t)(p*C+a)*C+b]; if(q>=0&&in[q]&&q!=a&&q!=b&&!(col(p,a,b)&&col(q,a,b))){ plain++; w+=(X(a)==X(b)||Y(a)==Y(b))?AX:1; } }
  for(int i=0;i<T;i++) if(S[i]!=p){ int k=0; for(int j=0;j<i;j++) if(S[j]!=p&&col(p,S[i],S[j])) k++; int t=k*(k-1)/2; plain+=t; w+=t*((X(p)==X(S[i])||Y(p)==Y(S[i]))?AX:1); } return w; }
int main(int c,char**v){ n=atoi(v[1]); T=atoi(v[2]); int mb=atoi(v[3]),want=atoi(v[4]); double secs=atof(v[5]); mt19937_64 g(atoi(v[6])); double t0=c>7?atof(v[7]):0.9,t1=c>8?atof(v[8]):0.12; int steps=c>9?atoi(v[9]):400000; if(c>10) AX=atoi(v[10]); C=n*n;
  M.assign((size_t)C*C*C,-1); for(int p=0;p<C;p++)for(int a=0;a<C;a++)for(int b=0;b<C;b++) if(a!=b&&p!=a&&p!=b){ int dx=X(b)-X(a),dy=Y(b)-Y(a),L=dx*dx+dy*dy,t=(2*X(p)-X(a)-X(b))*dx+(2*Y(p)-Y(a)-Y(b))*dy; if(!t||t*dx%L||t*dy%L) continue; int x=X(p)-t*dx/L,y=Y(p)-t*dy/L; if(x>=0&&y>=0&&x<n&&y<n) M[(size_t)(p*C+a)*C+b]=x*n+y; }
  auto s0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-s0).count();}; set<vector<int>> seen; uniform_real_distribution<double> U(0,1); int best=1<<30;
  while((int)seen.size()<want&&el()<secs){ vector<int> A(C); for(int i=0;i<C;i++)A[i]=i; shuffle(A.begin(),A.end(),g); S.assign(A.begin(),A.begin()+T); in.assign(C,0); for(int p:S) in[p]=1; vector<int> O(A.begin()+T,A.end()); int d;
    for(int it=0;it<steps;it++){ double t=t0*pow(t1/t0,(double)it/steps); int i=g()%T,o=g()%O.size(),p=S[i],q=O[o]; in[p]=0; int a=cost(p,d); S[i]=q; int b=cost(q,d); if(b<=a||U(g)<exp((a-b)/t)){ in[q]=1; O[o]=p; } else { S[i]=p; in[p]=1; } if(it%4096==0&&el()>secs) break; }
    int w=0,pl=0; for(int i=0;i<T;i++){ int p=S[i]; in[p]=0; w+=cost(p,d); pl+=d; in[p]=1; } best=min(best,w); if(w==pl&&w<=4*mb+(mb>0?3:0)){ vector<int> R=S; sort(R.begin(),R.end()); if(seen.insert(R).second){ for(int p:R) printf("%d ",p); puts(""); fflush(stdout); } } }
  fprintf(stderr,"n=%d T=%d: %zu sets, smallest total %d\n",n,T,seen.size(),best); }
