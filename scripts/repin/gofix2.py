import os
NEW=os.environ.get('NEW','/home/user/work/repin'); OLD=os.environ.get('OLD','/home/user/btclean')
# One pass over the hash and memmove proofs, which name absolute addresses in decimal and hex.
import re,glob,bisect
W='/home/user/work/'; fn={}
for l in open(W+'cmp-new26n-riscv64.tsv'):
    t=l.rstrip('\n').split('\t')
    if t[0]!='0x0' and t[2]!='0x0': fn[int(t[0],16)]=(int(t[2],16),int(t[1]),t[4],t[5])
place={}
for l in open(W+'refsn-riscv64.tsv'):
    t=l.split('\t'); place[int(t[3],16)]=int(t[4],16)
for l in open(W+'auipc.tsv'):
    t=l.split('\t'); place.setdefault(int(t[3],16),int(t[4],16))
ks=sorted(fn); used={}
pk=re.compile(r'runtime\.memmove|fips140|crypto/sha|ripemd160|scriptcrypto|chainhash|runtime\.memclr')
def new(v):
    i=bisect.bisect_right(ks,v)-1; b=ks[i]; n,z,st,name=fn[b]
    if v<b+z and st=='moved' and pk.search(name) and 'tramp' not in name:
        used[name]=used.get(name,0)+1; return n+v-b
    return place.get(v)
tot=0; left={}
for f in glob.glob(NEW+'/BtcLean/Impl/ISA/RV64/Go*/**/*.lean',recursive=True):
    s=open(f).read(); k=0
    def sub(m):
        global tot
        v=int(m[0],0)
        if v<0x10000 or v>0xb00000 or re.search(r'(maxHeartbeats|maxRecDepth)\s*$',s[max(0,m.start()-30):m.start()]): return m[0]
        r=new(v)
        if r is None: left.setdefault(m[0],set()).add(f.split('/RV64/')[1]); return m[0]
        tot+=1; return hex(r) if m[0].startswith('0x') else str(r)
    u=re.sub(r'(?<![\w."])(0x[0-9a-f]{5,8}|\d{5,9})(?![\w."])',sub,s)
    if u!=s: open(f,'w').write(u)
print('translated',tot); print(used); print({k:sorted(v)[:2] for k,v in left.items()})
