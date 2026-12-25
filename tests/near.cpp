// near.cpp - annealing for T-point sets with few or no four points on a circle or line. usage: near N T MAXBAD WANT SECS SEED
// Prints sets with at most MAXBAD bad quadruples whose rows and columns are fine (at most 3 points, all y1+y2 different): material for the hidden-set test.
#include <bits/stdc++.h>
#include <chrono>
#include <random>
using namespace std; int n,T; mt19937 g; struct P{int x,y;}; vector<P> S;
static bool bad(P a,P b,P c,P d){ long ax=a.x-d.x,ay=a.y-d.y,bx=b.x-d.x,by=b.y-d.y,cx=c.x-d.x,cy=c.y-d.y; return (ax*ax+ay*ay)*(bx*cy-cx*by)-(bx*bx+by*by)*(ax*cy-cx*ay)+(cx*cx+cy*cy)*(ax*by-bx*ay)==0; }
static int cost(P p,int skip){ int c=0; for(int i=0;i<T;i++) if(i!=skip) for(int j=0;j<i;j++) if(j!=skip) for(int k=0;k<j;k++) if(k!=skip) c+=bad(S[i],S[j],S[k],p); 
  for(int d=0;d<2;d++){ auto X=[&](P q){return d?q.y:q.x;}; auto Y=[&](P q){return d?q.x:q.y;}; vector<char> u(2*n,0); for(int i=0;i<T;i++) if(i!=skip) for(int j=0;j<i;j++) if(j!=skip&&X(S[i])==X(S[j])) u[Y(S[i])+Y(S[j])]=1; int in=0; for(int i=0;i<T;i++) if(i!=skip&&X(S[i])==X(p)){ c+=20*u[Y(S[i])+Y(p)]; in++; } if(in>2) c+=20; } return c; }
int main(int c,char**v){ n=atoi(v[1]); T=atoi(v[2]); int mb=atoi(v[3]),want=atoi(v[4]); double secs=atof(v[5]); g.seed(atoi(v[6])); auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; set<string> seen; uniform_real_distribution<double> U(0,1);
  while((int)seen.size()<want&&el()<secs){ vector<P> all; for(int x=0;x<n;x++)for(int y=0;y<n;y++) all.push_back({x,y}); shuffle(all.begin(),all.end(),g); S.assign(all.begin(),all.begin()+T); vector<P> out(all.begin()+T,all.end()); const int IT=60000;
    for(int it=0;it<IT&&el()<secs;it++){ double t=1.6*pow(0.12,(double)it/IT); int i=g()%T,o=g()%out.size(); int a=cost(S[i],i),b=cost(out[o],i); if(b<=a||U(g)<exp((a-b)/t)) swap(S[i],out[o]);
      if(it%200==0&&it>IT/3){ int q=0; for(int a=0;a<T;a++) q+=cost(S[a],a); if(q==0||(q<=4*mb&&mb>0&&q<20)){ vector<P> R=S; sort(R.begin(),R.end(),[](P a,P b){return a.x!=b.x?a.x<b.x:a.y<b.y;}); string s; for(P p:R) s+=to_string(p.x*n+p.y)+" "; if(seen.insert(s).second){ printf("%s\n",s.c_str()); fflush(stdout); if((int)seen.size()>=want) return 0; break; } } } } } }
