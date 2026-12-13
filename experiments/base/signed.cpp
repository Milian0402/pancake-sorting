#include <algorithm>
#include <cstdlib>
#include <cstdint>
#include <cstring>
using namespace std;
struct State {int8_t a[36];};
static unsigned mask;
static long long visits,cap;
static int n,ans[36],length;
static bool any(int x){return (mask>>abs(x))&1u;}
static bool ok(int x,int y){
    return x+1==y||(any(x)&&-x+1==y)||(any(y)&&x+1==-y)||(any(x)&&any(y)&&x-1==y);
}
static bool rec(const State&s,int slack,int depth,int prev){
    if(++visits>cap)return false;
    auto t=s.a;
    int direct[40],setup[40],other[40],a=0,b=0,c=0;
    for(int k=1;k<=n;k++){
        if(ok(t[k-1],t[k]))continue;
        if(prev==k || (k==1&&any(t[0]))) continue;
        if(ok(-t[0],t[k]))direct[a++]=k;
        else if(slack>0){
            int z=t[k-1];
            bool productive=false;
            for(int j=0;j<=n;j++)if(j!=k-1&&ok(z,j<k?-t[j]:t[j])){productive=true;break;}
            if(productive)setup[b++]=k;
            else if(slack>=2)other[c++]=k;
        }
    }
    if(!a&&!b&&!c){
        for(int i=0;i<n;i++)if(!ok(t[i],t[i+1]))return false;
        length=depth;return true;
    }
    for(int i=0;i<a+b+c;i++){
        int k=i<a?direct[i]:i<a+b?setup[i-a]:other[i-a-b];
        State u=s;
        for(int j=0;j<k;j++)u.a[j]=-s.a[k-j-1];
        ans[depth]=k;
        if(rec(u,slack-(i>=a),depth+1,k))return true;
        if(visits>cap)return false;
    }
    return false;
}
extern "C" int getpath(int* p,int n_,unsigned m,int limit, long long cap_,int *out){
    n=n_;cap=cap_; visits=0; mask=m;
    State s={};s.a[n]=n+1;int slack=limit;
    for(int i=n-1;i>=0;i--){
        s.a[i]=p[i];slack-=!ok(s.a[i],s.a[i+1]);
    }
    if(slack<0)return -1;
    if(rec(s,slack,0,0)){copy(ans,ans+length,out);return length;}
    return visits>cap?-2:-1;
}
