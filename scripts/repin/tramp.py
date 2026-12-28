import os
NEW=os.environ.get('NEW','/home/user/work/repin'); OLD=os.environ.get('OLD','/home/user/btclean')
# The linker renumbers RV64 trampolines. Name the ones the covered callers really reach.
import re,subprocess
W='/home/user/work/'
def nm(p):
    a,n={},{}
    for l in subprocess.run(['go','tool','nm',p],capture_output=True,text=True).stdout.splitlines():
        t=l.split(None,2)
        if len(t)==3 and t[1] in 'Tt': a[t[2]]=int(t[0],16); n[int(t[0],16)]=t[2]
    return a,n
old,_=nm(W+'bin/pin/btcd-riscv64'); _,new=nm(W+'bin/new26n/btcd-riscv64')
cov={int(l.split('\t')[2],16) for l in open(W+'covered.tsv') if l.startswith('RV64')}
reach={}
for l in open(W+'refsn-riscv64.tsv'):
    t=l.split('\t'); c=int(t[0],16); o,m=int(t[3],16),int(t[4],16)
    if c in cov: reach.setdefault(o,set()).add(m)
files=[NEW+'/Verification/ISA/main.go',NEW+'/Verification/ISA/blocks.tsv']
g=open(files[0]).read(); const={}
for m in re.finditer(r'^(?:const )?\t?(\w+)\s*= (?:(\w+) \+ )?"([^"]*)"$',g,re.M):
    const[m[1]]=const.get(m[2],'')+m[3]
split=[]
for p in files:
    s=open(p).read(); n=0
    def sub(m):
        global n
        prefix=const.get(m[1],'') if m[1] else ''
        name=prefix+m[2]; o=old.get(name); t=reach.get(o)
        if not t: return m[0]
        if len(t)>1: split.append((name,sorted(new[x] for x in t))); return m[0]
        nn=new[next(iter(t))]
        if nn==name: return m[0]
        assert nn.startswith(prefix),(name,nn)
        n+=1; return m[0].replace(m[2],nn[len(prefix):])
    pat=r'(?:(\w+) \+ )?"([^"\n]*-tramp\d+)"' if p.endswith('.go') else r'()(?<=\t)([^\t\n]*-tramp\d+)(?=\t)'
    s=re.sub(pat,sub,s); open(p,'w').write(s); print(p.rsplit('/',1)[1],'renamed',n)
print('two trampolines for one old one:',split)
