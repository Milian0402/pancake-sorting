#include <cstdio>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
#include <cstring>
using namespace std;
using U=uint64_t;
struct Token{unsigned char a,b;};
struct Word{int m;Token t[118];};
struct Facts{int n;U links[60],ban[60];};
struct Step{int depth,x,y,prior;const Step* prev;};
long long calls[10],failures=0;
int target;
U bit(int a){return U(1)<<a;}
bool connect(Facts&f,int x,int y){
    if(f.links[x]&bit(y))return true;
    if(f.ban[x]&bit(y)||__builtin_popcountll(f.links[y])>=2||__builtin_popcountll(f.links[x])>=2)return false;
    int a=x,b=0,len=1;
    while(U pick=f.links[a]&~bit(b)){
        b=a;a=__builtin_ctzll(pick);len++;
        if(a==y){if(len<target)return false;break;}
    }
    f.links[x]|=bit(y);f.links[y]|=bit(x);return true;
}
bool forbid(Facts&f,int a,int b){
    if(!a||!b)return true;
    if(f.links[a]&bit(b))return false;
    f.ban[a]|=bit(b);f.ban[b]|=bit(a);return true;
}
void deny(const Word&,const Facts&,int,int,const Step*);
void rev(Word& w,int i,int j){
    if(i>j)return;
    reverse(w.t+i,w.t+j+1);for(int a=i;a<=j;a++)swap(w.t[a].a,w.t[a].b);
}
void finish(const Word &p,const Facts&f,const Step* s){
    if(!s){
        ++failures;
        if(failures<=2){
            for(int j=0;j<p.m;j++)printf("%d ",p.t[j].a);
            printf("| ");
            for(int i=1;i<=f.n;i++)for(int j=i+1;j<=f.n;j++)if(f.links[i]&bit(j))printf("%d-%d ",i,j);
            puts("");fflush(stdout);
        }
        if(failures>=1000)exit(1);
        return;
    }
    if(s->prior==-1){finish(p,f,s->prev);return;}
    Word q=p;
    int j=0;while(j<p.m&&p.t[j].a!=s->x)j++;
    assert(j<p.m&&p.t[j].b==s->y);
    int x=s->x,y=s->y;
    rev(q,0,j-1);
    memmove(q.t+1,q.t,j*sizeof(Token));
    q.t[0]={(unsigned char)x,(unsigned char)x};
    q.t[j+1]={(unsigned char)y,(unsigned char)y};
    q.m++;
    assert(q.m<=117);
    memcpy(q.t+j+2,p.t+j+1,(p.m-j-1)*sizeof(Token));
    if(!s->prior)deny(q,f,s->depth,y,s->prev);
    else finish(q,f,s->prev);
}
void attempt(Word w,Facts f,int k,int prior,const Step*prev,int j){
    int x=w.t[0].a,y=w.t[j].a;
    assert(j>1);
    if(!forbid(f,w.t[j-1].b,y))return;
    rev(w,1,j-1);
    memmove(w.t,w.t+1,(j-1)*sizeof(Token));
    w.t[j-1]={(unsigned char)x,(unsigned char)y};
    memmove(w.t+j,w.t+j+1,(w.m-j-1)*sizeof(Token));w.m--;
    Step pos={k,x,y,prior,prev};
    deny(w,f,k-1,0,&pos);
}
void deny(const Word&w,const Facts&f,int k,int prior,const Step*prev){
    calls[k]++;
    int x=w.t[0].a;
    if(w.t[0].a!=w.t[0].b||k==1){
        U allow=0;
        for(int i=0;i<w.m;i++)if(w.t[i].a!=w.t[i].b)allow|=bit(w.t[i].b);
        if(f.links[x]&~allow)return;
        U options=allow&~f.links[x]&~f.ban[x];
        int need=2-__builtin_popcountll(f.links[x]);
        if(need==0){finish(w,f,prev);return;}
        for(;options;options&=options-1){
            int a=__builtin_ctzll(options);Facts newf=f;
            if(!connect(newf,x,a))continue;
            if(need==1){finish(w,newf,prev);continue;}
            for(U rest=options&(options-1);rest;rest&=rest-1){
                Facts more=newf;if(connect(more,x,__builtin_ctzll(rest)))finish(w,more,prev);
            }
        }
        return;
    }
    U old=f.links[x]&~bit(prior);
    int fixed=old?__builtin_ctzll(old):0;
    for(int i=1;i<w.m;i++){
        int y=w.t[i].b;
        if((fixed&&y!=fixed)||(prior&&y==prior))continue;
        int j=i;Word p=w;Facts g=f;
        if(!y){
            assert(f.n<56);y=++g.n;
            memmove(p.t+j+2,p.t+j,(p.m-j)*sizeof(Token));
            p.m+=2;p.t[++j]={(unsigned char)y,(unsigned char)y};
        }
        if(!connect(g,x,y))continue;
        if(p.t[j].a!=y){
            if(prior)finish(p,g,prev);else deny(p,g,k,y,prev);
            continue;
        }
        if(j==1)continue;
        if(p.t[j-1].a){attempt(p,g,k,prior,prev,j);continue;}
        if(j>=3){
            Word q=p;
            memmove(q.t+j-1,q.t+j,(q.m-j)*sizeof(Token));q.m--;
            attempt(q,g,k,prior,prev,j-1);
        }
        assert(g.n<56);unsigned char z=++g.n;
        memmove(p.t+j+1,p.t+j,(p.m-j)*sizeof(Token));p.m++;
        p.t[j]={z,z};
        attempt(p,g,k,prior,prev,j+1);
    }
}
int main(){
    // Names 1, 2 and 3 denote the initial top, higher neighbor and lower
    // neighbor. Marking 2 as already tested forces 3 as first target.
    target=11;
    Facts f={};f.n=3;connect(f,1,2);connect(f,1,3);
    Word w={6,{{1,1},{0,0},{2,2},{0,0},{3,3},{0,0}}};
    deny(w,f,5,2,nullptr);
    printf("failed views %lld, calls",failures);
    for(int i=1;i<=5;i++)printf(" %lld",calls[i]);
    puts("");
    return failures!=0;
}
