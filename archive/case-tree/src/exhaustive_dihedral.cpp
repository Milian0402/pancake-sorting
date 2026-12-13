#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif
struct Scan{
 int n,L,A,BW,G,COST;size_t F,N;std::vector<int32_t> mp;std::vector<uint8_t> reps,terminal;std::vector<uint32_t> tr;std::vector<uint16_t> base;
 Scan(int n_,int l,int a,int b,int g,int c):n(n_),L(l),A(a),BW(b),G(g),COST(c){build_reps();build_trans();}
 uint32_t ranktail(const uint8_t*p)const{uint32_t r=0;for(int i=1;i<n;++i){int c=0;for(int j=i+1;j<n;++j)if(p[j]<p[i])++c;r=r*(n-i)+c;}return r;}
 bool canon(uint8_t*p)const{
   int off=p[0];for(int i=0;i<n;++i)p[i]=uint8_t((int(p[i])-off+n)%n);
   for(int i=1;i<n;++i){int a=p[i],b=(n-a)%n;if(a<b)return true;if(a>b){for(int j=1;j<n;++j)p[j]=uint8_t((n-p[j])%n);return false;}}
   return true;
 }
 inline bool adj(int a,int b)const{int d=std::abs(a-b);return d==1||d==n-1;}
 inline bool is_terminal(const uint8_t*p)const{for(int i=0;i+1<n;++i)if(!adj(p[i],p[i+1]))return false;return true;}
 inline int sgap(int x)const{x%=n;if(x<0)x+=n;if(x>n/2)x-=n;return x;}
 uint16_t pot(const uint8_t*p)const{
  struct C{int len,sgn,left,right;};C cs[16];int nc=0,S=0,B=0,H=0,i=0;
  while(i<n){int j=i;while(j+1<n&&adj(p[j],p[j+1]))++j;int len=j-i+1,sg=0;if(len>1)sg=((int(p[i+1])-int(p[i])+n)%n==1)?1:-1;cs[nc++]={len,sg,p[i],p[j]};if(len==1)++S;else ++B;i=j+1;}
  for(int z=0;z+1<nc;++z){auto&a=cs[z];auto&b=cs[z+1];if(a.len>1&&b.len>1&&a.sgn==b.sgn&&std::abs(sgap(b.left-a.right))==3)++H;}
  return uint16_t(A*S+BW*B+G*H);
 }
 void build_reps(){F=1;for(int i=2;i<n;++i)F*=i;mp.assign(F,-1);std::vector<uint8_t>tail(n-1);std::iota(tail.begin(),tail.end(),1);std::vector<uint8_t>p(n);p[0]=0;size_t id=0;do{for(int i=1;i<n;++i)p[i]=tail[i-1];bool keep=true;for(int i=1;i<n;++i){int a=p[i],b=(n-a)%n;if(a<b){keep=true;break;}if(a>b){keep=false;break;}}if(keep){uint32_t r=ranktail(p.data());mp[r]=int32_t(id++);reps.insert(reps.end(),p.begin(),p.end());}}while(std::next_permutation(tail.begin(),tail.end()));N=id;std::cerr<<"n="<<n<<" fulltail="<<F<<" reps="<<N<<" expected="<<F/2<<"\n";if(N!=F/2)exit(3);base.resize(N);
  terminal.resize(N);
#pragma omp parallel for schedule(static)
  for(long long z=0;z<(long long)N;++z){auto*p=&reps[size_t(z)*n];base[z]=pot(p);terminal[z]=uint8_t(is_terminal(p));}
 }
 void build_trans(){tr.resize(N*(n-1));
#pragma omp parallel for schedule(static)
  for(long long z=0;z<(long long)N;++z){uint8_t q[16];auto*p=&reps[size_t(z)*n];for(int k=2;k<=n;++k){std::copy(p,p+n,q);std::reverse(q,q+k);canon(q);uint32_t r=ranktail(q);int32_t id=mp[r];if(id<0){std::cerr<<"missing map\n";std::abort();}tr[size_t(z)*(n-1)+(k-2)]=uint32_t(id);}}
  reps.clear();reps.shrink_to_fit();mp.clear();mp.shrink_to_fit();
 }
 int run(){std::vector<uint16_t>cur=base,nxt(N),best(N,65535);std::cerr<<"DP L="<<L<<" weights="<<A<<','<<BW<<','<<G<<" cost="<<COST<<"\n";
  for(int d=1;d<=L;++d){
#pragma omp parallel for schedule(static)
   for(long long z=0;z<(long long)N;++z){uint16_t v=65500;auto*t=&tr[size_t(z)*(n-1)];for(int j=0;j<n-1;++j)v=std::min(v,cur[t[j]]);nxt[z]=uint16_t(v+COST);}cur.swap(nxt);
#pragma omp parallel for schedule(static)
   for(long long z=0;z<(long long)N;++z)best[z]=std::min(best[z],cur[z]);
   uint64_t fails=0;int worst=-999;
#pragma omp parallel for reduction(+:fails) reduction(max:worst)
   for(long long z=0;z<(long long)N;++z){if(terminal[z])continue;int df=int(best[z])-int(base[z]);if(df>0){++fails;worst=std::max(worst,df);}}
   std::cerr<<"depth="<<d<<" fails="<<fails<<" worst="<<(fails?worst:-1)<<"\n";
  }
  uint64_t fails=0;int worst=-999;for(size_t z=0;z<N;++z){if(terminal[z])continue;int df=int(best[z])-int(base[z]);if(df>0){++fails;worst=std::max(worst,df);}}
  std::cout<<"n,L,A,B,G,cost,orbits,covered,fails,worst\n"<<n<<','<<L<<','<<A<<','<<BW<<','<<G<<','<<COST<<','<<N<<','<<(N*size_t(2*n))<<','<<fails<<','<<(fails?worst:-1)<<"\n";return fails?1:0;
 }
};
int main(int ac,char**av){int n=ac>1?std::stoi(av[1]):12,L=ac>2?std::stoi(av[2]):14,A=ac>3?std::stoi(av[3]):4,B=ac>4?std::stoi(av[4]):6,G=ac>5?std::stoi(av[5]):0,C=ac>6?std::stoi(av[6]):3;if(n>12||n<4)return 2;return Scan(n,L,A,B,G,C).run();}
