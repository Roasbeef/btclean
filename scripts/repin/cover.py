# Join the covered images with the comparison of one variant.
import subprocess,sys
from collections import Counter,defaultdict
v=sys.argv[1]
arch={'RV64':'riscv64','AMD64':'amd64'}
def syms(p):
    o=subprocess.run(['go','tool','nm','-size','-n',p],capture_output=True,text=True).stdout
    r={}
    for l in o.splitlines():
        t=l.split(None,3)
        if len(t)==4: r.setdefault(int(t[0],16),[]).append((t[3],t[2]))
    return r
for A,a in arch.items():
    cmp={}
    for l in open(f'cmp-{v}-{a}.tsv'):
        o,os,n,ns,st,name=l.rstrip('\n').split('\t')
        cmp.setdefault(int(o,16),[]).append((st,int(os),int(ns),name))
    cnt=Counter(); out=[]
    for l in open('covered.tsv'):
        t=l.rstrip('\n').split('\t')
        if t[0]!=A: continue
        x=int(t[2],16)
        if x in cmp:
            st=cmp[x][0]; k=st[0].split()[0]
            cnt['code '+k]+=1
            if k!='moved': out.append((t[1],t[4],st))
        else:
            cnt['data']+=1
    print(v,A,dict(cnt))
    for o in out: print('  ',o)
