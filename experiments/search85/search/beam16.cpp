#include <algorithm>
#include <vector>
#include <cstdint>
#include <cstring>
#include <unordered_set>
using namespace std;
struct T {uint8_t l,r;};
struct St {T t[64]; int n;int slack,d;uint8_t word[64];int score;};
uint64_t adj[64];
inline bool edge(int a,int b){return adj[a]>>b&1;}
inline T rev(T x){return {x.r,x.l};}
inline void copyN(T *dest,const T*src,int len){
    if(len>0)__builtin_memcpy(dest,src,len*sizeof(T));
}
inline void reverseN(T*dest,const T*src,int len){
    for(int i=0;i<len;i++)dest[i]=rev(src[len-1-i]);
}
uint64_t rng;
inline unsigned int roll(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng>>32;}
int gain(T a,T b){return 21-5*(int(a.l==a.r)+int(b.l==b.r));}
extern "C" int solve(const int* inp, int n, const int* links,int m, int a,int b,int c, int mode, int lim, long long cap_, int*out){
    St root={};root.n=n;
    fill(adj,adj+64,0);
    for(int i=0;i<2*m;i+=2){
        int l=links[i],r=links[i+1]; adj[l]|=1ULL<<r; adj[r]|=1ULL<<l;
    }
    for(int i=0;i<n;i++)root.t[i]={uint8_t(inp[2*i]),uint8_t(inp[2*i+1])};
    rng=(uint64_t(lim)+1)*0x82e897341ed82d4bULL;
    vector<St> now{root},next;
    unordered_set<uint64_t> seen;
    int width=cap_,random=mode%50;
    for(int level=0;level<m&&!now.empty();level++){
        next.clear();seen.clear();
        for(const auto&s:now){
            int x=s.t[0].l;
            uint64_t right=0,left=0;
            uint8_t idx[64];
            for(int i=0;i<s.n;i++){auto t=s.t[i];left|=1ULL<<t.l;idx[t.l]=i;idx[t.r]=i;}
            auto put=[&](St&u,int k,int k2,int g){
                u.slack=s.slack+g-10*(1+(k2!=0));
                u.d=s.d;memcpy(u.word,s.word,s.d);u.word[u.d++]=k;if(k2)u.word[u.d++]=k2;
                if(u.slack>=0){copy(u.word,u.word+u.d,out);return true;}
                if(u.slack < -11*(m-level-1))return false;
                uint64_t hash=1,bb=0,bs=0,L=0;
                for(int i=0;i<u.n;i++){
                    auto t=u.t[i];hash=(hash*0x9E3779B185EBCA87ULL)^(t.l*64+t.r);
                    L|=1ULL<<t.l;
                    if(t.l!=t.r){bb|=adj[t.l]&bs;bs|=1ULL<<t.r;}
                }
                if(!seen.insert(hash).second)return false;
                int score=u.slack + int(roll()%(random+1));
                if((adj[u.t[0].l]&L))score+=11;
                if(mode>=50)score+=4*__builtin_popcountll(bb);
                u.score=score;
                next.push_back(u);
                return false;
            };
            St u;u.n=s.n-1;
            for(int k=1;k<s.n;k++){
                auto nxt=s.t[k];if(!edge(x,nxt.l))continue;
                reverseN(u.t,s.t,k);
                u.t[k-1].r=nxt.r;copyN(u.t+k,s.t+k+1,s.n-k-1);
                if(put(u,k,0,gain(s.t[0],nxt)))return u.d;
            }
            for(int i=0;i<s.n;i++){
                auto t=s.t[i];
                left&=~(1ULL<<t.l);
                uint64_t partners=adj[t.r]&(right|left);
                right|=1ULL<<t.r;
                if((i==0&&t.l==t.r)||i+1<s.n&&edge(x,s.t[i+1].l))continue;
                while(partners){
                    int y=__builtin_ctzll(partners);partners^=1ULL<<y;
                    int j=idx[y];auto b=s.t[j];
                    if(j<i){
                        copyN(u.t,s.t+j+1,i-j);
                        u.t[i-j-1].r=b.l;
                        reverseN(u.t+i-j,s.t,j);
                        copyN(u.t+i,s.t+i+1,s.n-i-1);
                    }else{
                        reverseN(u.t,s.t+i+1,j-i-1);
                        copyN(u.t+j-i-1,s.t,i+1);
                        u.t[j-1].r=b.r;
                        copyN(u.t+j,s.t+j+1,s.n-j-1);
                    }
                    if(put(u,i+1,j<i?i-j:j,gain(t,b)))return u.d;
                }
            }
        }
        if(next.size()>width){
            nth_element(next.begin(),next.begin()+width,next.end(),[](auto&x,auto&y){return x.score>y.score;});next.resize(width);
        }
        now.swap(next);
    }
    return 0;
}
