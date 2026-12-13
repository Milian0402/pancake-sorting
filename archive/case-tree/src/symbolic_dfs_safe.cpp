#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

static constexpr uint16_t GAP=1023;
static constexpr int BASE=32,BITS=10;
struct State { std::array<uint64_t,5> w{}; uint8_t n=0; bool operator==(State const&o)const{return n==o.n&&w==o.w;} };
static inline uint64_t hstate(State const&s){uint64_t x=s.w[0]^std::rotl(s.w[1],13)^std::rotl(s.w[2],26)^std::rotl(s.w[3],39)^std::rotl(s.w[4],52)^((uint64_t)s.n*0x9e3779b97f4a7c15ULL);x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;x^=x>>31;return x;}
static inline uint16_t get(State const&s,int i){int p=i*BITS,q=p>>6,r=p&63;uint64_t x=s.w[q]>>r;if(r>54)x|=s.w[q+1]<<(64-r);return x&1023;}
static inline void setv(State&s,int i,uint16_t v){int p=i*BITS,q=p>>6,r=p&63;uint64_t m=1023ULL<<r;s.w[q]=(s.w[q]&~m)|((uint64_t)v<<r);if(r>54){int z=64-r;uint64_t m2=(1ULL<<(BITS-z))-1;s.w[q+1]=(s.w[q+1]&~m2)|((uint64_t)v>>z);}}
static inline uint16_t revt(uint16_t x){return x==GAP?x:(x%BASE)*BASE+x/BASE;}
static State make_state(std::vector<uint16_t>const&v){if(v.size()>32)throw std::runtime_error("too many tokens");State s;s.n=(uint8_t)v.size();for(int i=0;i<s.n;i++)setv(s,i,v[i]);return s;}
static State flipstate(State const&s,int cut,std::array<std::array<uint8_t,32>,32>const&e){std::array<uint16_t,32>a{},o{};int m=0;for(int i=cut-1;i>=0;--i)a[m++]=revt(get(s,i));for(int i=cut;i<s.n;++i)a[m++]=get(s,i);int k=0;for(int i=0;i<m;i++){uint16_t x=a[i];if(x!=GAP&&k&&o[k-1]!=GAP){auto y=o[k-1];if(e[y%BASE][x/BASE]){o[k-1]=(y/BASE)*BASE+x%BASE;continue;}}o[k++]=x;}State z;z.n=k;for(int i=0;i<k;i++)setv(z,i,o[i]);return z;}
static inline std::pair<int,int> counts(State const&s){int a=0,b=0;for(int i=0;i<s.n;i++){auto x=get(s,i);if(x==GAP)continue;(x/BASE==x%BASE?a:b)++;}return{a,b};}

struct Slot { State key; uint32_t epoch=0; uint8_t depth=0; };
class FlatBest {
    std::vector<Slot> tab; size_t mask=0,sz_=0; uint32_t epoch_=1;
    void insert_raw(State const&s,uint8_t d){size_t i=hstate(s)&mask;while(tab[i].epoch==epoch_)i=(i+1)&mask;tab[i].epoch=epoch_;tab[i].key=s;tab[i].depth=d;++sz_;}
    void grow(){auto old=std::move(tab);size_t oldmask=mask;tab.assign((oldmask+1)*2,{});mask=tab.size()-1;sz_=0;for(auto const&x:old)if(x.epoch==epoch_)insert_raw(x.key,x.depth);}
public:
    FlatBest(size_t init=2048){size_t n=1;while(n<init)n<<=1;tab.resize(n);mask=n-1;}
    void reset(){sz_=0;if(++epoch_==0){for(auto&x:tab)x.epoch=0;epoch_=1;}}
    size_t size()const{return sz_;} size_t capacity()const{return tab.size();}
    bool dominated_or_set(State const&s,uint8_t d){if((sz_+1)*10>tab.size()*7)grow();size_t i=hstate(s)&mask;for(;;){auto&x=tab[i];if(x.epoch!=epoch_){x.epoch=epoch_;x.key=s;x.depth=d;++sz_;return false;}if(x.key==s){if(x.depth<=d)return true;x.depth=d;return false;}i=(i+1)&mask;}}
};
struct Solver {
    std::array<std::array<uint8_t,32>,32> e{}; std::array<uint8_t,32> cc{};
    int A,B,C,p0,maxd,max_net; uint64_t cap,nodes=0; FlatBest&best; std::vector<int>path,answer;
    Solver(FlatBest&bt):best(bt){}
    int future_net(State const&s){std::array<int,32>ns{},nb{};for(int i=0;i<s.n;i++){auto x=get(s,i);if(x==GAP)continue;int c=cc[x/BASE];if(x/BASE==x%BASE)ns[c]++;else nb[c]++;}int net=0;for(int c=0;c<32;c++){int n=ns[c]+nb[c];if(n<=1)continue;net+=A*ns[c]+B*nb[c]-B-C*(n-1);}return net;}
    bool dfs(State const&s,int d){if(++nodes>cap)return false;auto[sx,bx]=counts(s);int slack=p0-A*sx-B*bx-C*d;if(d&&slack>=0){answer=path;return true;}if(d==maxd)return false;if(slack+future_net(s)<0)return false;int rem=maxd-d;if(slack<0&&max_net>0&&(-slack+max_net-1)/max_net>rem)return false;if(best.dominated_or_set(s,d))return false;
        struct Cand{State s;uint8_t cut;int score;};std::array<Cand,32>v;int nv=0,pc=A*sx+B*bx;
        for(int cut=1;cut<=s.n;cut++){State z=flipstate(s,cut,e);if(z==s)continue;auto[sz,bz]=counts(z);int gain=pc-(A*sz+B*bz);Cand q{z,(uint8_t)cut,gain*32-cut};int j=nv;while(j>0&&v[j-1].score<q.score){v[j]=v[j-1];--j;}v[j]=q;++nv;}
        for(int i=0;i<nv;i++){path.push_back(v[i].cut);if(dfs(v[i].s,d+1))return true;path.pop_back();if(nodes>cap)return false;}return false;
    }
};
static std::vector<std::string>split(std::string const&s,char c){std::vector<std::string>v;std::stringstream ss(s);std::string x;while(std::getline(ss,x,c))v.push_back(x);return v;}
int main(int argc,char**argv){if(argc<3){std::cerr<<"usage in out [depth cap A B C]\n";return 2;}int D=argc>3?stoi(argv[3]):9;uint64_t cap=argc>4?stoull(argv[4]):2000000;int A=argc>5?stoi(argv[5]):18,B=argc>6?stoi(argv[6]):24,C=argc>7?stoi(argv[7]):11;
    std::ifstream in(argv[1]);std::ofstream out(argv[2]);out<<"id\tstatus\tdepth\tpath\tnodes\tseen\tcapacity\tseconds\n";FlatBest best(2048);std::string line;int row=0;
    while(std::getline(in,line)){auto c=split(line,'\t');if(c.size()<3)continue;std::vector<uint16_t>v;int maxnode=0;for(auto&t:split(c[2],';')){if(t=="g")v.push_back(GAP);else{auto p=split(t,',');int a=stoi(p[0]),b=stoi(p[1]);if(a>=BASE||b>=BASE)throw std::runtime_error("node id too large");maxnode=std::max({maxnode,a,b});v.push_back(a*BASE+b);}}
        std::array<int,32>par;for(int i=0;i<32;i++)par[i]=i;auto find=[&](int x){while(par[x]!=x){par[x]=par[par[x]];x=par[x];}return x;};auto uni=[&](int a,int b){a=find(a);b=find(b);if(a!=b)par[b]=a;};for(auto x:v)if(x!=GAP&&x/BASE!=x%BASE)uni(x/BASE,x%BASE);
        best.reset();Solver so(best);so.A=A;so.B=B;so.C=C;so.max_net=std::max({2*A-B-C,A-C,B-C,1});so.maxd=D;so.cap=cap;
        if(c.size()>3&&!c[3].empty())for(auto&z:split(c[3],',')){auto p=split(z,'-');int a=stoi(p[0]),b=stoi(p[1]);so.e[a][b]=so.e[b][a]=1;uni(a,b);}for(int i=0;i<=maxnode;i++)so.cc[i]=find(i);
        State st=make_state(v);auto[s,b]=counts(st);so.p0=A*s+B*b;auto t0=std::chrono::steady_clock::now();bool ok=so.dfs(st,0);auto t1=std::chrono::steady_clock::now();std::string status=ok?"pass":(so.nodes>cap?"cap":"fail");out<<c[0]<<'\t'<<status<<'\t'<<so.answer.size()<<'\t';for(int i=0;i<(int)so.answer.size();i++){if(i)out<<',';out<<so.answer[i];}out<<'\t'<<so.nodes<<'\t'<<best.size()<<'\t'<<best.capacity()<<'\t'<<std::chrono::duration<double>(t1-t0).count()<<'\n';out.flush();if(++row%1000==0)std::cerr<<"done "<<row<<" cap "<<best.capacity()<<"\n";}
}
