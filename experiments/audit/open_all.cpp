// Verify the opening lemma on every circular-gap input at selected sizes.
// Fix the top label to 0 by rotation. The reversal of label order is
// counted separately, so multiplication by n restores all labeled inputs.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <algorithm>
using namespace std;
int n,a[32];uint64_t total,backs,firstFails;
bool near(int u,int v){return abs(u-v)==1||abs(u-v)==n-1;}
int wt(){
    int ans=0;
    for(int i=0;i<n;){
        int j=i+1;
        while(j<n&&near(a[j-1],a[j]))j++;
        ans+=j-i==1?21:28;
        i=j;
    }
    return ans;
}
bool ok(int depth,bool &revisit){
    if(21*n-wt()-13*depth>=4)return true;
    if(depth==4)return false;
    for(int k=n-1;k>=2;k--){
        if(!near(a[0],a[k])||near(a[k-1],a[k]))continue;
        reverse(a,a+k);
        bool works=ok(depth+1,revisit);
        reverse(a,a+k);
        if(works)return true;
        if(!depth)return false;
        revisit=true;
    }
    return false;
}
void make(int pos,unsigned mask){
    if(pos==n){
        total++;
        bool revisit=false;
        if(!ok(0,revisit)){
            cerr<<"Counterexample ";
            for(int i=0;i<n;i++)cerr<<a[i]<<" ";
            cerr<<endl;exit(1);
        }
        backs+=revisit;
        return;
    }
    for(unsigned b=mask;b;b&=b-1){
        int x=__builtin_ctz(b);
        if(near(a[pos-1],x))continue;
        a[pos]=x;make(pos+1,mask^(1u<<x));
    }
}
int main(int argc,char**argv){
    int hi=argc>1?atoi(argv[1]):12;
    if(hi>14||hi<10)return 2;
    for(n=10;n<=hi;n++){
        total=backs=0;
        make(1,(1u<<n)-2);
        cout<<n<<" checked "<<total<<" represented "<<n*total<<" used backtracking "<<backs<<endl;
    }
}
