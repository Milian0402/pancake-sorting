// Fast candidate generator for ordinary unsigned pancake sorting.
// Prefixes have physical lengths. The fixed sentinel on the right has value n.
#include <cstdint>
#include <vector>
#include <algorithm>
#include <numeric>
#include <cstdlib>
using namespace std;

using U=uint64_t;
struct Random {
    U state;
    unsigned next() {
        state^=state<<13;state^=state>>7;state^=state<<17;
        return state>>32;
    }
};
static inline bool join(int x,int y){return abs(x-y)==1;}
static inline int index_after(int j,int k){return j<k ? k-1-j : j;}
struct Stack {
    vector<int> p,loc,path;
    int g,s;
    U hash;
    int n() const{return int(p.size())-1;}
    int at(int j,int k) const{return p[index_after(j,k)];}
    int look(int k)const {
        // Count direct joins available after a candidate cut.
        const int x=p[k-1];
        int z=0;
        for(int y:{x-1,x+1})if(y>=0){
            int j=index_after(loc[y],k);
            if(j>=2 && !join(at(j-1,k),y))z++;
        }
        return z;
    }
};
struct Choice {
    int rank,src,k,g,s;
    U hash;
    bool operator<(const Choice&b)const{return rank<b.rank;}
};
U linkhash(int a,int b) {
    U h=U(min(a,b))*0x9E3779B185EBCA87ULL+U(max(a,b))*0xD6E8FEB86659FD93ULL;
    h=(h^(h>>30))*0xBF58476D1CE4E5B9ULL;
    return h^(h>>27);
}
extern "C" int beam(const int* input,int n,int cap,int width,int seed,int*out){
    if(n<=1)return 0;
    if(n>200000||cap<1||width<1||width>512)return -1;
    Random rnd{U(seed+1)*0x9E3779B185EBCA87ULL};
    vector<Stack> cur(width),next(width);
    Stack &r=cur[0];
    r.p.assign(input,input+n);r.p.push_back(n);
    r.loc.resize(n+1);r.g=0;r.s=0;r.hash=0;
    for(int j=0;j<=n;j++){
        int x=r.p[j];if(x<0||x>n)return -1;
        r.loc[x]=j;
        if(j==n)break;
        if(!join(x,r.p[j+1])){
            r.g++; r.s+=(j==0||!join(x,r.p[j-1]));
        }
    }
    if(!r.g)return 0;
    int count=1;
    vector<Choice> options;options.reserve(width*24);
    for(int d=1;d<=cap;d++){
        options.clear();
        for(int i=0;i<count;i++){
            const Stack &q=cur[i];
            const int x=q.p[0];
            bool direct=false;
            auto emit=[&](int k,bool hit,int look){
                int y=q.p[k],g=q.g-int(hit);
                if(g+d>cap)return;
                int s=q.s;
                if(hit){
                    s-=int(!join(x,q.p[1]));
                    s-=int(k<n&&!join(y,q.p[k+1]));
                }
                // Ranking only. No optimality assumption enters verification.
                int rank=80*g-7*s-42*(look>0)-12*(look==2)+int(rnd.next()%27);
                U h=q.hash^linkhash(q.p[k-1],y)^linkhash(x,y);
                options.push_back({rank,i,k,g,s,h});
            };
            for(int y:{x-1,x+1})if(y>=0){
                int k=q.loc[y];
                if(k>=2&&!join(y,q.p[k-1])){
                    direct=true;emit(k,true,q.look(k));
                }
            }
            // In the wider search, keep setup choices near the end even
            // when a direct join looks tempting.
            bool explore=width>12 && q.g<=10;
            if((direct&&!explore)||q.g+d>cap)continue;
            int last=q.path.empty()?0:q.path.back();
            int nm=0;
            int start=rnd.next()%(n-1);
            // Random cyclic scan. Include setup moves with no immediate gain
            // when the state cannot be improved in two flips.
            for(int j=0;j<n-1;j++){
                int k=2+((start+j)%(n-1));
                if(k==last||join(q.p[k-1],q.p[k])||join(x,q.p[k]))continue;
                int look=q.look(k);
                if(explore||look||nm<2){emit(k,false,look);nm++;}
                if(nm>=9)break;
            }
        }
        if(options.empty())return -1;
        int pool=min<int>(options.size(),width*2);
        if(pool<int(options.size()))nth_element(options.begin(),options.begin()+pool,options.end());
        sort(options.begin(),options.begin()+pool);
        count=0;
        for(int j=0;j<pool&&count<width;j++){
            auto &o=options[j];
            bool seen=false;
            for(int h=0;h<count;h++)if(next[h].hash==o.hash){seen=true;break;}
            if(seen)continue;
            const Stack &q=cur[o.src];
            Stack &a=next[count++];
            a=q;a.g=o.g;a.s=o.s;a.hash=o.hash;
            a.path.push_back(o.k);
            reverse(a.p.begin(),a.p.begin()+o.k);
            for(int h=0;h<o.k;h++)a.loc[a.p[h]]=h;
            if(!a.g&&is_sorted(a.p.begin(),a.p.end())){
                copy(a.path.begin(),a.path.end(),out);
                return d;
            }
        }
        cur.swap(next);
    }
    return -1;
}
