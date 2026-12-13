// Standalone audit of the binary proof graph, using no Lean or generator code.
// Each memo entry includes the program offset as well as the entire renamed view.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;

using Edge = pair<int,int>;
using Parts = vector<Edge>;
const Edge gap{-1,-1};
string dataFile;
void require(bool ok) {
  if (!ok) throw runtime_error("invalid certificate");
}
struct Cursor {
  size_t pos;
  int digit() {
    int x = dataFile.at(pos++) - 33;
    require(0 <= x && x < 94);
    return x;
  }
  int number(int size) {
    int64_t k = 0, power = 1;
    while (size--) { k += power * digit(); power *= 94; }
    require(k <= INT32_MAX);
    return int(k);
  }
  vector<int> word() {
    int n = digit(), width = 1;
    if (n == 93) { n = number(2); width = 2; }
    vector<int> w(n);
    for (int &v:w) v = number(width);
    return w;
  }
};

Edge edge(int x,int y) { return {min(x,y),max(x,y)}; }
int price(const Parts &p) {
  int sum = 0;
  for (auto [x,y]:p) if (x != -1) sum += x == y ? 21 : 28;
  return sum;
}
int applyWord(Parts &p,const Parts &e,const vector<int> &w) {
  int turns = 0;
  for (int k:w) {
    size_t i = k/2;
    if (k%2 == 0) {
      require(i <= p.size());
      reverse(p.begin(),p.begin()+i);
      for (size_t j=0;j<i;++j) swap(p[j].first,p[j].second);
      ++turns;
    } else {
      require(i+1 < p.size() && p[i]!=gap && p[i+1]!=gap);
      auto pairNeeded = edge(p[i].second,p[i+1].first);
      require(find(e.begin(),e.end(),pairNeeded)!=e.end());
      p[i].second = p[i+1].second;
      p.erase(p.begin()+i+1);
    }
  }
  return turns;
}

uint64_t payments=0,closures=0,hits=0;
struct Totals { uint64_t count; int depth; };
unordered_map<string,Totals> memo;
Totals audit(int pc,Parts p,Parts e,int depth) {
  require(depth>0);
  Cursor c{size_t(pc)};
  int op=c.digit();
  if (op==0) {
    int before=price(p);
    int cost=13*applyWord(p,e,c.word());
    int after=price(p);
    require(before>after && before>=after+cost);
    ++payments;
    return {1,1};
  }
  // Normalize all visible labels in physical order, dropping unused edges.
  unordered_map<int,int> id;
  for (auto &[x,y]:p) if (x!=-1) {
    const bool single=x==y;
    require(id.emplace(x,int(id.size())).second);
    if (!single) require(id.emplace(y,int(id.size())).second);
    x=id.at(x); y=id.at(y);
  }
  int z=int(id.size());
  Parts links;
  for (auto [u,v]:e) if (id.count(u) && id.count(v))
    links.push_back(edge(id.at(u),id.at(v)));
  e.swap(links); sort(e.begin(),e.end());
  string key=to_string(pc)+"|";
  auto append=[&](const Parts &s) {
    for (auto [x,y]:s) {
      require(x>=-1 && y>=-1 && x<250 && y<250);
      key.push_back(char(x+1)); key.push_back(char(y+1));
    }
    key.push_back(char(255));
  };
  append(p); append(e);
  auto cached=memo.find(key);
  if (cached!=memo.end()) {
    require(cached->second.depth<=depth);
    ++hits; return cached->second;
  }
  vector<pair<Parts,Parts>> children;
  if (op==1) {
    require(p.empty()); return {1,1};
  } else if (op==2) {
    int i=c.number(2),bot=c.digit();
    require(p.at(i)==gap && bot<=1);
    Parts t=p; t.erase(t.begin()+i);
    children.emplace_back(t,e);
    for (int end:{z,z+1}) {
      t=p;
      t.insert(t.begin()+i+bot,{z,end});
      children.emplace_back(t,e);
    }
  } else if (op==3) {
    Parts r=p;
    applyWord(r,e,c.word());
    auto last=c.word();
    require(!r.empty() && r[0]!=gap);
    auto [x,b]=r[0];
    for (size_t i=1;i<r.size();i++) if (r[i]!=gap) {
      auto [u,v]=r[i];
      Parts a=e; a.push_back(edge(x,u));
      children.emplace_back(p,a);
      if (u!=v) { a.back()=edge(x,v); children.emplace_back(p,a); }
    }
    if (children.empty()) {
      Parts t=p, a=e; a.push_back(edge(x,b));
      t.erase(remove(t.begin(),t.end(),gap),t.end());
      int before=price(t), turns=applyWord(t,a,last), after=price(t);
      bool paid=before>after && before>=after+13*turns;
      bool finish=t.size()==1 && t[0]!=gap && (before+24>=13*(turns+4) ||
        (t[0].first==t[0].second && turns==0));
      require(paid||finish);
      ++closures;
    }
    for (size_t i=0;i<p.size();i++) if (p[i]==gap) {
      for (int j=0;j<3;j++) {
        Parts t=p,a=e;
        t.insert(t.begin()+i,{gap,Edge{z,z+(j!=0)}});
        a.push_back(edge(x,z+(j==2)));
        children.emplace_back(t,a);
      }
    }
  } else if (op==4) {
    Parts t; size_t i=0;
    for (int k:c.word()) {
      if (k==0) { if (i<p.size()) t.push_back(p[i++]); }
      else { t.push_back(gap); i+=k-1; }
    }
    while (i<p.size()) t.push_back(p[i++]);
    children.emplace_back(t,e);
  } else require(false);
  require(size_t(c.number(2))==children.size());
  Totals total{1,1};
  for (const auto &child:children) {
    int next=c.number(5);
    require(next<pc);
    Totals sub=audit(next,child.first,child.second,depth-1);
    total.count+=sub.count;
    total.depth=max(total.depth,1+sub.depth);
  }
  memo.emplace(key,total);
  return total;
}
int main() {
  ifstream f("tree.txt",ios::binary);
  dataFile.assign(istreambuf_iterator<char>(f),istreambuf_iterator<char>());
  require(dataFile.size()==48567695);
  Totals t=audit(48567674,{gap},{},34);
  cout<<"Expanded node occurrences "<<t.count<<"\nDepth "<<t.depth
      <<"\nCached state and address pairs "<<memo.size()<<"\nCache hits "<<hits
      <<"\nPaid word checks "<<payments<<"\nClosure checks "<<closures<<"\n";
}
