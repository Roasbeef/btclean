import os
NEW=os.environ.get('NEW','/home/user/work/repin'); OLD=os.environ.get('OLD','/home/user/btclean')
# Rewrite the bytes of the hash block functions, and fragments of them, from the new binaries.
import re,subprocess,glob,os
W='/home/user/work/'
def loader(a):
    o=subprocess.run(['readelf','-lW',W+f'bin/new26n/btcd-{a}'],capture_output=True,text=True).stdout
    segs=[[int(x,16) for x in (t[1],t[2],t[4])] for t in (l.split() for l in o.splitlines()) if t and t[0]=='LOAD']
    d=open(W+f'bin/new26n/btcd-{a}','rb').read()
    def rd(a,n):
        for off,va,fs in segs:
            if va<=a and a+n<=va+fs: return d[off+a-va:off+a-va+n]
    return rd
for arch,a in (('RV64','riscv64'),('X86','amd64')):
    rd=loader(a)
    for p in glob.glob(f'{NEW}/BtcLean/Impl/ISA/{arch}/Go*/BlockCode.lean'):
        s=open(p).read()
        at=int(re.search(r'^  base := 0x([0-9a-f]+)$',s,re.M)[1],16); n=int(re.search(r'^  size := (\d+)$',s,re.M)[1])
        h=rd(at,n).hex(); old=re.findall(r'^    "([0-9a-f]*)"$',s,re.M); w=len(old[0])
        new=[h[i:i+w] for i in range(0,len(h),w)]
        assert len(new)==len(old); changed=sum(x!=y for x,y in zip(old,new))
        it=iter(new); s=re.sub(r'^    "([0-9a-f]*)"$',lambda m:f'    "{next(it)}"',s,flags=re.M)
        open(p,'w').write(s); print(p.split('ISA/')[1],hex(at),n,'lines changed',changed,'of',len(old))
    # Fragments of the same code that a proof states as byte arrays.
    for p in glob.glob(f'{NEW}/BtcLean/Impl/ISA/{arch}/Go*/*.lean'):
        s=open(p).read()
        def sub(m):
            old=[int(x,0) for x in m[2].split(',')]
            b=rd(int(m[1],16),len(old))
            nl=chr(10); items=['0x%02x'%x for x in b]
            if bytes(old)==b: return m[0]
            return m[0][:m.start(2)-m.start(0)]+nl+nl.join('    '+', '.join(items[i:i+16])+(',' if i+16<len(items) else '') for i in range(0,len(items),16))+']'
        u=re.sub(r'base := (0x[0-9a-f]+)\s+bytes := #\[([^\]]*)\]',sub,s)
        if u!=s: open(p,'w').write(u); print('fragment',p.split('ISA/')[1])
