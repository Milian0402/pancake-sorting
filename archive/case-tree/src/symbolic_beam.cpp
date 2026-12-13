#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
static constexpr uint16_t GAP=1023;
static constexpr int BASE=32,BITS=10,MAXTOK=32,MAXD=32;
struct State{array<uint64_t,5>w{};uint8_t n=0;bool operator==(State const&o)const{return n==o.n&&w==o.w;}};
struct SH{size_t operator()(State const&s)const noexcept{uint64_t x=s.w[0]^rotl(s.w[1],13)^rotl(s.w[2],26)^rotl(s.w[3],39)^rotl(s.w[4],52)^((uint64_t)s.n*0x9e3779b97f4a7c15ULL);x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;x^=x>>31;return x;}};
static inline uint16_t get(State const&s,int i){int p=i*BITS,q=p>>6,r=p&63;uint64_t x=s.w[q]>>r;if(r>54)x|=s.w[q+1]<<(64-r);return x&1023;}
static inline void setv(State&s,int i,uint16_t v){int p=i*BITS,q=p>>6,r=p&63;uint64_t m=1023ULL<<r;s.w[q]=(s.w[q]&~m)|((uint64_t)v<<r);if(r>54){int z=64-r;uint64_t m2=(1ULL<<(BITS-z))-1;s.w[q+1]=(s.w[q+1]&~m2)|((uint64_t)v>>z);}}
static inline uint16_t revt(uint16_t x){return x==GAP?x:(x%BASE)*BASE+x/BASE;}
static State make_state(vector<uint16_t>const&v){if(v.size()>MAXTOK)throw runtime_error("too many tokens");State s;s.n=v.size();for(int i=0;i<s.n;i++)setv(s,i,v[i]);return s;}
static State flipstate(State const&s,int cut,array<array<uint8_t,32>,32>const&e){array<uint16_t,32>a{},o{};int m=0;for(int i=cut-1;i>=0;--i)a[m++]=revt(get(s,i));for(int i=cut;i<s.n;++i)a[m++]=get(s,i);int k=0;for(int i=0;i<m;i++){uint16_t x=a[i];if(x!=GAP&&k&&o[k-1]!=GAP){auto y=o[k-1];if(e[y%BASE][x/BASE]){o[k-1]=(y/BASE)*BASE+x%BASE;continue;}}o[k++]=x;}State z;z.n=k;for(int i=0;i<k;i++)setv(z,i,o[i]);return z;}
static inline pair<int,int> counts(State const&s){int a=0,b=0;for(int i=0;i<s.n;i++){auto x=get(s,i);if(x==GAP)continue;(x/BASE==x%BASE?a:b)++;}return{a,b};}
static vector<string> split(string const&s,char c){vector<string>v;stringstream ss(s);string x;while(getline(ss,x,c))v.push_back(x);return v;}
struct Node{State s;array<uint8_t,MAXD>path{};uint8_t d=0;int score=0,slack=0,future=0;};
int main(int argc,char**argv){if(argc<3){cerr<<"usage in out [depth width A B C variants]\n";return 2;}int D=argc>3?stoi(argv[3]):16,W=argc>4?stoi(argv[4]):2000,A=argc>5?stoi(argv[5]):18,B=argc>6?stoi(argv[6]):24,C=argc>7?stoi(argv[7]):11,V=argc>8?stoi(argv[8]):3;
 if(D>MAXD)throw runtime_error("depth too high");ifstream in(argv[1]);ofstream out(argv[2]);out<<"id\tstatus\tdepth\tpath\texpanded\tgenerated\tseconds\n";string line;int row=0;
 while(getline(in,line)){auto col=split(line,'\t');if(col.size()<3)continue;vector<uint16_t>vv;int maxnode=0;for(auto&t:split(col[2],';')){if(t=="g")vv.push_back(GAP);else{auto p=split(t,',');int a=stoi(p[0]),b=stoi(p[1]);maxnode=max({maxnode,a,b});vv.push_back(a*BASE+b);}}
  array<array<uint8_t,32>,32>e{};array<int,32>par;for(int i=0;i<32;i++)par[i]=i;auto find=[&](int x){while(par[x]!=x){par[x]=par[par[x]];x=par[x];}return x;};auto uni=[&](int a,int b){a=find(a);b=find(b);if(a!=b)par[b]=a;};for(auto x:vv)if(x!=GAP&&x/BASE!=x%BASE)uni(x/BASE,x%BASE);if(col.size()>3&&!col[3].empty())for(auto&z:split(col[3],',')){auto p=split(z,'-');int a=stoi(p[0]),b=stoi(p[1]);e[a][b]=e[b][a]=1;uni(a,b);}array<int,32>cc{};for(int i=0;i<=maxnode;i++)cc[i]=find(i);
  auto future_net=[&](State const&s){array<int,32>ns{},nb{};for(int i=0;i<s.n;i++){auto x=get(s,i);if(x==GAP)continue;int c=cc[x/BASE];if(x/BASE==x%BASE)ns[c]++;else nb[c]++;}int net=0;for(int c=0;c<32;c++){int n=ns[c]+nb[c];if(n<=1)continue;net+=A*ns[c]+B*nb[c]-B-C*(n-1);}return net;};
  State st=make_state(vv);auto[s0,b0]=counts(st);int p0=A*s0+B*b0;bool found=false;Node ans;uint64_t expanded=0,generated=0;auto t0=chrono::steady_clock::now();
  for(int variant=0;variant<V&&!found;variant++){
   vector<Node>beam(1);beam[0].s=st;unordered_map<State,uint8_t,SH>best;best.reserve((size_t)W*D*2);best[st]=0;
   for(int d=0;d<D&&!found;d++){
    vector<Node>cand;cand.reserve((size_t)beam.size()*MAXTOK);
    for(auto const&n:beam){expanded++;auto[sx,bx]=counts(n.s);int pc=A*sx+B*bx;for(int cut=1;cut<=n.s.n;cut++){State z=flipstate(n.s,cut,e);if(z==n.s)continue;generated++;auto[sz,bz]=counts(z);int nd=d+1,sl=p0-A*sz-B*bz-C*nd;if(sl>=0){ans=n;ans.s=z;ans.d=nd;ans.path[d]=cut;found=true;break;}int fut=future_net(z);if(sl+fut<0)continue;auto it=best.find(z);if(it!=best.end()&&it->second<=nd)continue;best[z]=nd;Node q=n;q.s=z;q.d=nd;q.path[d]=cut;q.slack=sl;q.future=fut;int gain=pc-(A*sz+B*bz);int gaps=0;for(int j=0;j<z.n;j++)if(get(z,j)==GAP)gaps++;
      if(variant%4==0)q.score=64*sl+13*fut+8*gain-2*z.n;
      else if(variant%4==1)q.score=32*sl+24*fut+16*gain-3*z.n;
      else if(variant%4==2)q.score=96*sl+5*fut+4*gain-gaps;
      else q.score=40*sl+16*fut+24*gain-4*z.n;
      cand.push_back(q);
    }if(found)break;}
    if(found)break;if(cand.empty())break;
    if((int)cand.size()>W){nth_element(cand.begin(),cand.begin()+W,cand.end(),[](Node const&a,Node const&b){return a.score>b.score;});cand.resize(W);}sort(cand.begin(),cand.end(),[](Node const&a,Node const&b){return a.score>b.score;});beam.swap(cand);
   }
  }
  auto t1=chrono::steady_clock::now();out<<col[0]<<'\t'<<(found?"pass":"unresolved")<<'\t'<<(found?(int)ans.d:0)<<'\t';if(found)for(int i=0;i<ans.d;i++){if(i)out<<',';out<<(int)ans.path[i];}out<<'\t'<<expanded<<'\t'<<generated<<'\t'<<chrono::duration<double>(t1-t0).count()<<'\n';out.flush();if(++row%1000==0)cerr<<"done "<<row<<"\n";
 }
}
