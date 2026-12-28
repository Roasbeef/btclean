import os
NEW=os.environ.get('NEW','/home/user/work/repin'); OLD=os.environ.get('OLD','/home/user/btclean')
# Data addresses the comparison does not pair: named symbols, and type descriptors found by content.
import subprocess,os,re
W='/home/user/work/'
os.environ['GOTOOLCHAIN']='go1.26.12'
def nm(p):
    r={}
    for l in subprocess.run(['go','tool','nm',p],capture_output=True,text=True).stdout.splitlines():
        t=l.split(None,2)
        if len(t)==3 and t[1] in 'RrDdBb': r.setdefault(t[2],[]).append(int(t[0],16))
    return r
def loader(path):
    o=subprocess.run(['readelf','-lW',path],capture_output=True,text=True).stdout
    segs=[[int(x,16) for x in (t[1],t[2],t[4])] for t in (l.split() for l in o.splitlines()) if t and t[0]=='LOAD']
    d=open(path,'rb').read()
    return d,segs
want={'riscv64':[0x52c1e0,0x550260],'amd64':[0xa53820,0xa77a40]}
for a in ('riscv64','amd64'):
    old,new=nm(W+f'bin/pin/btcd-{a}'),nm(W+f'bin/new26n/btcd-{a}')
    m={v[0]:new[k][0] for k,v in old.items() if len(v)==1 and len(new.get(k,[]))==1}
    # The method slots inside an interface table keep their offsets.
    sizes={}
    for l in subprocess.run(['go','tool','nm','-size',W+f'bin/pin/btcd-{a}'],capture_output=True,text=True).stdout.splitlines():
        t=l.split(None,3)
        if len(t)==4 and t[3].startswith('go:itab.'): sizes[int(t[0],16)]=int(t[1])
    slots={base+off:m[base]+off for base,size in sizes.items() if base in m for off in range(0,size,8)}
    m.update(slots)
    open(W+f'itab-{a}.tsv','w').write(''.join(f'{k:#x}\t{v:#x}\n' for k,v in sorted(slots.items())))
    (od,os_),(nd,ns)=loader(W+f'bin/pin/btcd-{a}'),loader(W+f'bin/new26n/btcd-{a}')
    for t in want[a]:
        off,va=next((off,va) for off,va,fs in os_ if va<=t<va+fs)
        key=od[off+t-va:off+t-va+24]; hits=[]
        for off2,va2,fs in ns:
            i=nd.find(key,off2,off2+fs)
            while i>=0: hits.append(va2+i-off2); i=nd.find(key,i+1,off2+fs)
        print(a,hex(t),[hex(h) for h in hits])
        if len(hits)==1: m[t]=hits[0]
    # Entries inside the jump tables that the proofs name one by one.
    if a=='amd64':
        an={int(x,16):int(y,16) for x,y in (l.split() for l in open(W+'anonn-amd64.tsv'))}
        for t in (0xb11f20,0xb12320):
            for k in range(0,0x400,8): m[t+k]=an[t]+k
    # Every image the proofs bind, by name: its base before and after regeneration.
    def bases(root):
        r={}
        import glob
        for f in glob.glob(root+'/BtcLean/Impl/ISA/*Images*.lean')+glob.glob(root+'/BtcLean/Impl/ISA/BlockImages/*.lean'):
            for x in re.finditer(r'^def btcd(RV64|AMD64)(\w*?)Base : BitVec 64 :=\s*(0x[0-9a-f]+)',open(f).read(),re.M):
                r[x[1],x[2]]=int(x[3],16)
        return r
    A='RV64' if a=='riscv64' else 'AMD64'; b0,b1=bases(OLD),bases(NEW)
    for k,v in b0.items():
        if k[0]==A and k in b1 and b1[k]!=v: m.setdefault(v,b1[k])
    open(W+f'extra-{a}.tsv','w').write(''.join(f'{k:#x}\t{v:#x}\n' for k,v in sorted(m.items())))
    print(a,len(m))
