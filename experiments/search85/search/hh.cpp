#include "smart.cpp"
int scores[144];
int codes[72];
void hint(const St&s,int slack,int idle,int prev,int depth,int extra){
    if(depth>13||++visits>cap)return;
    auto first=s.t[0];
    int x=min<int>(first.l,63);
    if(depth>0 && slack>=-7) {
        int i=first.l;
        scores[i]=max(scores[i],slack);
    }
    if(adj[x]){
        for(int k=1;k<s.n;k++){
            auto nxt=s.t[k];if(nxt.l>=63||!edge(x,nxt.l))continue;
            int gain=(first.r==x?A:B)+(nxt.l==nxt.r?A:B)-B-C;
            St u;u.n=s.n-1;
            for(int j=0;j<k;j++)u.t[j]=rev(s.t[k-j-1]);
            u.t[k-1].r=nxt.r;
            __builtin_memcpy(u.t+k,s.t+k+1,(s.n-k-1)*sizeof(T));
            hint(u,slack+gain,idle,-1,depth+1,extra);
        }
    }
    if(!idle||visits>=cap||prev>0&&extra==0)return;
    for(int k=1;k<=s.n;k++){
        if(k==prev||(k==1&&first.l==first.r)||(k<s.n&&s.t[k].l<63&&edge(x,s.t[k].l)))continue;
        int z=s.t[k-1].r;
        if(z>=63)z=63;
        bool ok=false;
        for(int j=0;j<k-1;j++) if(s.t[j].r<63&&edge(z,s.t[j].r))ok=true;
        for(int j=k;j<s.n;j++) if(s.t[j].l<63&&edge(z,s.t[j].l))ok=true;
        if(!ok&&(extra<=0||idle<=1))continue;
        St u;flip(s,k,u);
        hint(u,slack-C,idle-1,k,depth+1,extra-(prev>0));
    }
}
extern "C" int gethint(const int* inp,int n,const int* links,int m,int*out){
    St s; s.n=n;int g=0;
    for(int i=0;i<n;i++){
        int a=inp[2*i],b=inp[2*i+1];
        if(a==63){a=64+2*g;b=65+2*g;g++;}
        s.t[i]={uint8_t(a),uint8_t(b)};
    }
    A=16;B=21;C=10;fill(adj,adj+64,0);
    for(int i=0;i<m;i++){
        int a=links[2*i],b=links[2*i+1];
        adj[a]|=1ULL<<b;adj[b]|=1ULL<<a;
    }
    fill(scores,scores+144,-100);
    visits=0;cap=11000;
    hint(s,0,4,-1,0,1);
    copy(scores,scores+144,out);return visits;
}
