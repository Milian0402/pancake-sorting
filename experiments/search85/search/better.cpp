#include <algorithm>
#include <cstdint>
using namespace std;
struct T {uint8_t l,r;};
struct St {T t[72]; int n;};
unsigned long long adj[64];
long long visits, cap;
int path[72],A,B,C,hit;
inline bool edge(int a,int b){return adj[a]>>b&1;}
inline T rev(T x){return {x.r,x.l};}
inline void flip(const St&s,int k,St&u) {
    u.n=s.n;
    for(int j=0;j<k;j++)u.t[j]=rev(s.t[k-j-1]);
    __builtin_memcpy(u.t+k,s.t+k,(s.n-k)*sizeof(T));
}
int depthLim, preference;
bool dfs(const St& s,int slack,int idle,int prev,int depth,int extra) {
    if(++visits>cap || depth>=depthLim)return false;
    int x=s.t[0].l;
    if(adj[x]){
        for(int k=1;k<s.n;k++) {
            auto nxt=s.t[k];if(!edge(x,nxt.l))continue;
            int gain=(s.t[0].r==x?A:B)+(nxt.l==nxt.r?A:B)-B-C;
            path[depth]=k;
            if(slack+gain>=0){hit=depth+1;return true;}
            if(depth+1>=depthLim||(!adj[s.t[k-1].r]&&idle==0&&k>1))continue;
            St u;u.n=s.n-1;
            for(int j=0;j<k;j++)u.t[j]=rev(s.t[k-j-1]);
            u.t[k-1].r=nxt.r;
            __builtin_memcpy(u.t+k,s.t+k+1,(s.n-k-1)*sizeof(T));
            if(dfs(u,slack+gain,idle,-1,depth+1,extra))return true;
        }
    }
    if(!idle || visits>=cap || depth+2>depthLim || (prev>0&&extra<=0))return false;
    uint64_t right=0,left=0;
    for(int i=1;i<s.n;i++)left|=1ULL<<s.t[i].l;
    int choices[72],nc=0,also[72],n2=0;
    for(int j=0;j<s.n;j++){
        int z=s.t[j].r;
        int k=j+1;
        if(prev!=k&&!(k==1&&x==z)&&!(k<s.n&&edge(x,s.t[k].l))){
            if(adj[z] & (right|left)){
                choices[nc++]=k;
            }else if(extra>0 && idle>=2 && depth+3<=depthLim)also[n2++]=k;
        }
        right|=1ULL<<z;
        if(k<s.n)left&=~(1ULL<<s.t[k].l);
    }
    for(int i=0;i<nc;i++){
        int k=choices[preference?nc-1-i:i];
        St u;flip(s,k,u);
        path[depth]=k;
        if(dfs(u,slack-C,idle-1,k,depth+1,extra-(prev>0)))return true;
        if(visits>=cap)return false;
    }
    if(extra<=0)return false;
    for(int i=0;i<n2;i++){
        int k=also[preference?n2-1-i:i];
        St u;flip(s,k,u);path[depth]=k;
        if(dfs(u,slack-C,idle-1,k,depth+1,extra-(prev>0)))return true;
        if(visits>=cap)return false;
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
    depthLim=58;
    if(mode==0 || mode==1) {
        preference=mode;
        if(dfs(s,0,idle,-1,0,20)){copy(path,path+hit,out);return hit;}
        return visits>=cap?-1:0;
    }
    for(int i=0;i<7;i++){
        preference=i%2;
        long long old=visits;
        int d[]={3,6,3,4,5,8,7};
        int r[]={10,16,10,12,15,20,20};
        int ex[]={0,0,1,1,1,0,2};
        int frac[]={22,4,8,6,5,8,5};
        if(mode==3&&i>=2)break;
        cap=old+cap_/frac[i];
        depthLim=r[i];
        if(dfs(s,0,min(idle,d[i]),-1,0,ex[i])){copy(path,path+hit,out);return hit;}
        if(idle<=d[i] && ex[i]>=idle && depthLim>=m+idle && visits<cap)break;
    }
    return -1;
}
