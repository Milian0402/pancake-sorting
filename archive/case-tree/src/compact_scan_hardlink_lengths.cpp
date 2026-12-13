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
struct Scanner{
 int m,L,A,BW,G,COST,nlabels,bcount,O;size_t P,N;std::vector<int> lens,lo,hi;std::vector<int8_t>bitpos;std::vector<uint8_t>perms;std::vector<uint32_t>trans;std::vector<uint16_t>toggles;
 Scanner(int L_,int a,int b,int g,int c,std::vector<int> ls):m((int)ls.size()),L(L_),A(a),BW(b),G(g),COST(c),lens(std::move(ls)){
  if(m>15||m<1)exit(2);bitpos.assign(m,-1);bcount=0;lo.resize(m);hi.resize(m);nlabels=0;for(int x=0;x<m;++x){if(lens[x]<1)exit(2);lo[x]=nlabels;nlabels+=lens[x];hi[x]=nlabels-1;if(lens[x]>1)bitpos[x]=bcount++;}O=1<<bcount;build();N=P*size_t(O);
 }
 uint32_t rankp(std::vector<uint8_t>const&p)const{uint32_t r=0;for(int i=0;i<m;++i){int c=0;for(int j=i+1;j<m;++j)if(p[j]<p[i])++c;r=r*(m-i)+c;}return r;}
 void build(){P=1;for(int i=2;i<=m;++i)P*=i;perms.resize(P*m);trans.resize(P*m);toggles.resize(P*m);std::vector<uint8_t>p(m);std::iota(p.begin(),p.end(),0);size_t id=0;do{std::copy(p.begin(),p.end(),perms.begin()+id*m);for(int k=1;k<=m;++k){auto q=p;std::reverse(q.begin(),q.begin()+k);trans[id*m+k-1]=rankp(q);uint16_t t=0;for(int i=0;i<k;++i){int bp=bitpos[p[i]];if(bp>=0)t^=uint16_t(1u<<bp);}toggles[id*m+k-1]=t;}++id;}while(std::next_permutation(p.begin(),p.end()));}
 inline bool neg(int x,int o)const{int bp=bitpos[x];return bp>=0&&(o>>bp&1);}inline int le(int x,int o)const{return neg(x,o)?hi[x]:lo[x];}inline int re(int x,int o)const{return neg(x,o)?lo[x]:hi[x];}
 inline bool joins(int a,int b,int o)const{int d=std::abs(re(a,o)-le(b,o));return d==1||d==nlabels-1;}
 inline int sgap(int x)const{x%=nlabels;if(x<0)x+=nlabels;if(x>nlabels/2)x-=nlabels;return x;}
 uint16_t pot(size_t pr,int o)const{
  struct R{int left,right,len,sgn;bool block;};R rs[16];int nr=0,S=0,B=0,H=0;auto*p=&perms[pr*m];int i=0;
  while(i<m){int j=i;while(j+1<m&&joins(p[j],p[j+1],o))++j;int len=0;for(int z=i;z<=j;++z)len+=lens[p[z]];bool bl=len>1;int left=le(p[i],o),right=re(p[j],o),sgn=0;if(bl){int d=(right-left+nlabels)%nlabels;sgn=(d==len-1)?1:-1;}if(!bl)++S;else ++B;rs[nr++]={left,right,len,sgn,bl};i=j+1;}
  for(int z=0;z+1<nr;++z){auto&a=rs[z];auto&b=rs[z+1];if(a.block&&b.block&&a.sgn==b.sgn&&std::abs(sgap(b.left-a.right))==3)++H;}
  return uint16_t(A*S+BW*B+G*H);
 }
 std::string state_str(size_t id)const{size_t pr=id/O;int o=id%O;std::ostringstream ss;auto*p=&perms[pr*m];for(int i=0;i<m;++i){if(i)ss<<' ';int x=p[i];ss<<(neg(x,o)?'-':'+')<<x<<'['<<lens[x]<<']';}return ss.str();}
 int run(){std::vector<uint16_t>base(N),allowed(N),cur(N),nxt(N),best(N,65535);std::vector<uint8_t>terminal(N);std::cerr<<"m="<<m<<" N="<<N<<" nlabels="<<nlabels<<" lengths=";for(int x:lens)std::cerr<<x<<',';std::cerr<<"\n";
#pragma omp parallel for schedule(static)
  for(long long pr0=0;pr0<(long long)P;++pr0){size_t pr=pr0;auto*p=&perms[pr*m];for(int o=0;o<O;++o){size_t id=pr*size_t(O)+o;base[id]=cur[id]=pot(pr,o);bool one_run=true;for(int i=0;i+1<m;++i)if(!joins(p[i],p[i+1],o)){one_run=false;break;}terminal[id]=uint8_t(one_run);uint16_t a=0;if(lens[p[0]]>1&&(m==1||!joins(p[0],p[1],o)))a|=1;for(int k=2;k<m;++k)if(!joins(p[k-1],p[k],o))a|=uint16_t(1u<<(k-1));a|=uint16_t(1u<<(m-1));allowed[id]=a;}}
  for(int d=1;d<=L;++d){
#pragma omp parallel for schedule(static)
   for(long long pr0=0;pr0<(long long)P;++pr0){size_t pr=pr0;for(int o=0;o<O;++o){size_t id=pr*size_t(O)+o;uint16_t v=65500,bits=allowed[id];while(bits){int kk=__builtin_ctz((unsigned)bits);bits&=bits-1;size_t ni=size_t(trans[pr*m+kk])*O+size_t(o^toggles[pr*m+kk]);v=std::min(v,cur[ni]);}nxt[id]=uint16_t(v+COST);}}
   cur.swap(nxt);
#pragma omp parallel for schedule(static)
   for(long long id=0;id<(long long)N;++id)best[id]=std::min(best[id],cur[id]);
  }
  uint64_t fails=0;int worst=-999;size_t wi=0;for(size_t id=0;id<N;++id){if(terminal[id])continue;int def=int(best[id])-int(base[id]);if(def>0){++fails;if(def>worst){worst=def;wi=id;}}}
  std::cout<<"m,nlabels,A,B,G,cost,L,states,fails,worst,witness\n"<<m<<','<<nlabels<<','<<A<<','<<BW<<','<<G<<','<<COST<<','<<L<<','<<N<<','<<fails<<','<<(fails?worst:-1)<<','<<(fails?state_str(wi):"")<<"\n";return fails?1:0;
 }
};
int main(int ac,char**av){if(ac<7){std::cerr<<"usage L A B G COST len1 len2 ...\n";return 2;}int L=std::stoi(av[1]),A=std::stoi(av[2]),B=std::stoi(av[3]),G=std::stoi(av[4]),C=std::stoi(av[5]);std::vector<int>ls;for(int i=6;i<ac;++i)ls.push_back(std::stoi(av[i]));return Scanner(L,A,B,G,C,std::move(ls)).run();}
