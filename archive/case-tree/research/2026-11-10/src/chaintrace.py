# Independent check of the chain search: best run of immediate glues from the top, with a trace.
import sys
sys.setrecursionlimit(10000)
def runs(p,n):
    out=[];i=0
    while i<len(p):
        j=i
        if i+1<len(p) and (p[i+1]-p[i])%n in (1,n-1):
            d=(p[i+1]-p[i])%n; j=i+1
            while j+1<len(p) and (p[j+1]-p[j])%n==d: j+=1
        out.append((i,j)); i=j+1
    return out
def show(p,n): return ' '.join(str(p[a]) if a==b else '[%s]'%' '.join(map(str,p[a:b+1])) for a,b in runs(p,n))
def options(p,n):
    r=runs(p,n); start={a:(a,b) for a,b in r}; pos={v:i for i,v in enumerate(p)}
    te=r[0][1]; top=p[0]; res=[]
    for w in ((top+1)%n,(top-1)%n):
        q=pos[w]
        if q<=te or q not in start: continue
        ws=start[q][1]==q; ts=te==0
        res.append((q, 1 if ts and ws else (7 if ts or ws else 13)))
    return res
def best(p,n,d):
    if d==0: return 0,[]
    b=(0,[])
    for q,g in options(p,n):
        p2=p[:q][::-1]+p[q:]
        v,path=best(p2,n,d-1)
        if g+v>b[0]: b=(g+v,[(q,g)]+path)
    return b
for line in sys.stdin:
    p=list(map(int,line.split()))
    if not p: continue
    n=len(p); D=int(sys.argv[1]) if len(sys.argv)>1 else 12
    v,path=best(p,n,D); print('best slack',v,'in',len(path),'glues')
    for q,g in path:
        print('  %-3d +%-2d %s'%(q,g,show(p,n))); p=p[:q][::-1]+p[q:]
    print('         ',show(p,n))
