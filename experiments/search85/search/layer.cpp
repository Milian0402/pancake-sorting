#include <algorithm>
#include <cstdint>
#include <cstring>
using namespace std;
struct T {uint8_t l,r;};
struct St {T t[64]; int n;};
uint64_t adj[64];
long long visits, cap;
int path[72],A,B,C,hit;
inline bool edge(int a,int b){return adj[a]>>b&1;}
inline T rev(T x){return {x.r,x.l};}
inline void copyN(T *dest,const T*src,int len){
    if(len>0)__builtin_memcpy(dest,src,len*sizeof(T));
}
inline void reverseN(T*dest,const T*src,int len){
    for(int i=0;i<len;i++)dest[i]=rev(src[len-1-i]);
}
int dir, stepcap, seed=0;
int mt[64];
bool dfs2(const St& s,int slack,int idle,int depth){
    if(++visits>cap)return false;
    int x=s.t[0].l;
    St u;u.n=s.n-1;
    if(adj[x]){
        for(int k=1;k<s.n;k++){
            auto nxt=s.t[k];if(!edge(x,nxt.l))continue;
            int gain=(s.t[0].r==x?A:B)+(nxt.l==nxt.r?A:B)-B-C;
            path[depth]=k;
            if(slack+gain>=0){hit=depth+1;return true;}
            if((!adj[s.t[k-1].r]&&idle==0&&k>1))continue;
            reverseN(u.t,s.t,k);
            u.t[k-1].r=nxt.r;
            copyN(u.t+k,s.t+k+1,s.n-k-1);
            if(dfs2(u,slack+gain,idle,depth+1))return true;
            if(visits>=cap)return false;
        }
    }
    if(!idle)return false;
    uint64_t right=0,left=0;
    uint8_t idx[64];
    for(int i=0;i<s.n;i++){
        auto t=s.t[i]; left|=1ULL<<t.l;
        idx[t.l]=i;idx[t.r]=i;
    }
    for(int ord=0;ord<s.n;ord++){
        int i=(dir?s.n-1-ord:ord);
        auto t=s.t[i];
        if(dir){
            if(!ord){right=0;left=0;for(int z=0;z<s.n;z++)right|=1ull<<s.t[z].r;}
            right&=~(1ULL<<t.r);
        }else left&=~(1ULL<<t.l);
        uint64_t partners=adj[t.r]&(left|right);
        if(dir)left|=1ULL<<t.l;
        else right|=1ULL<<t.r;
        if(!partners||(i==0&&t.l==x&&t.r==x)||(i+1<s.n&&edge(x,s.t[i+1].l)))continue;
        while(partners){
            int y=__builtin_ctzll(partners);partners&=partners-1;
            int j=idx[y];
            auto b=s.t[j];
            int gain=(t.l==t.r?A:B)+(b.l==b.r?A:B)-B-2*C;
            path[depth]=i+1;
            path[depth+1]=(j<i?i-j:j);
            if(slack+gain>=0){hit=depth+2;return true;}
            if(j<i){
                if(idle==1&&!adj[s.t[j+1].l])continue;
                copyN(u.t,s.t+j+1,i-j);
                u.t[i-j-1].r=b.l;
                reverseN(u.t+i-j,s.t,j);
                copyN(u.t+i,s.t+i+1,s.n-i-1);
            }else{
                if(idle==1 && j>i+1 && !adj[s.t[j-1].r])continue;
                reverseN(u.t,s.t+i+1,j-i-1);
                copyN(u.t+j-i-1,s.t,i+1);
                u.t[j-1].r=b.r;
                copyN(u.t+j,s.t+j+1,s.n-j-1);
            }
            long long prior=cap;
            if(depth<=4 && stepcap){
                int width=stepcap;
                for(int l=0;l<depth;l+=2)width=max(16,width/4);
                cap=min(cap,visits+width);
            }
            if(dfs2(u,slack+gain,idle-1,depth+2))return true;
            cap=prior;
            if(visits>=cap)return false;
        }
    }
    return false;
}
extern "C" int solve(const int* inp, int n, const int* links,int m, int a,int b,int c, int mode, int lim, long long cap_, int*out){
    cap=cap_; visits=0; A=a;B=b;C=c;St s;s.n=n;
    fill(adj,adj+64,0);
    for(int i=0;i<2*m;i+=2){
        int l=links[i],r=links[i+1]; adj[l]|=1ULL<<r; adj[r]|=1ULL<<l;
    }
    int ns=0;
    for(int i=0;i<n;i++){
        int l=inp[2*i],r=inp[2*i+1];s.t[i]={uint8_t(l),uint8_t(r)};
        if(l==r&&adj[l])ns++;
    }
    int idle=((a-c)*ns+(b-c)*(m-ns))/c;
    if(lim>=0)idle=min(idle,lim);
    dir=mode%2;stepcap=mode/2;
    if(dfs2(s,0,idle,0)){copy(path,path+hit,out);return hit;}
    return visits>=cap?-1:0;
}
