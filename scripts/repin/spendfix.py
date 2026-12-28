import os
NEW=os.environ.get('NEW','/home/user/work/repin'); OLD=os.environ.get('OLD','/home/user/btclean')
# Modules shared by both targets name message addresses of each. Translate a literal that only one
# target's old binary refers to.
import re,glob
W='/home/user/work/'; R=NEW+'/'
place={}
for a in ('riscv64','amd64'):
    d={}
    for l in open(W+f'refsn-{a}.tsv'):
        x=l.split('\t'); d[int(x[3],16)]=int(x[4],16)
    for l in open(W+f'extra-{a}.tsv'):
        k,v=l.split(); d.setdefault(int(k,16),int(v,16))
    place[a]=d
n=0; miss=[]
for f in glob.glob(R+'BtcLean/Impl/ISA/Spend/**/*.lean',recursive=True)+[R+'Verification/ISA/EngineCheck.lean']:
    s=open(f).read()
    def sub(m):
        global n
        v=int(m[0],16)
        if v<0x400000 or v%4096==0: return m[0]
        hit={d[v] for d in place.values() if v in d}
        if len(hit)!=1: miss.append((f.split('ISA/')[-1],m[0],len(hit))); return m[0]
        new=next(iter(hit))
        if new!=v: n+=1
        return hex(new)
    u=re.sub(r'(?<![\w.])0x[0-9a-f]{6,7}(?![\w.])',sub,s)
    if u!=s: open(f,'w').write(u)
print('translated',n,'left',miss[:10],len(miss))
