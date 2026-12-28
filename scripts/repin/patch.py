import os
NEW=os.environ.get('NEW','/home/user/work/repin'); OLD=os.environ.get('OLD','/home/user/btclean')
# Move the extractor's btcd constants to another pair of binaries.
import re,sys,hashlib
w='/home/user/work/'; p=NEW+'/Verification/ISA/main.go'; s=open(p).read()
an={a:{int(x,16):int(y,16) for x,y in (l.split() for l in open(f'{w}anonn-{a}.tsv'))} for a in ('riscv64','amd64')}
for a in ('riscv64','amd64'):
    old,new=(hashlib.sha256(open(f'{w}bin/{v}/btcd-{a}','rb').read()).hexdigest() for v in ('pin','new26n'))
    assert s.count(old)==1; s=s.replace(old,new)
def sub(m):
    r,a=int(m[2],16),int(m[3],16)
    return f'{m[1]}{an["riscv64"][r]:#x}, {an["amd64"][a]:#x},'
s,n=re.subn(r'(\{"\w+", )(0x[0-9a-f]+), (0x[0-9a-f]+),',sub,s); print('types',n)
fix={0x58e458:0x59feb0,0x587f22:an['riscv64'][0x587f22],0xab5c9f:0xac371e,0xaaf953:an['amd64'][0xaaf953],0xb11f20:an['amd64'][0xb11f20],0xb12320:an['amd64'][0xb12320],0x5d0940:0x5e2bb8,0x5d1020:0x5e32a0,0xb155e0:an['amd64'][0xb155e0],0xb0ada0:an['amd64'][0xb0ada0]}
for o,v in fix.items():
    c=s.count(f'{o:#x}'); assert c,hex(o); s=s.replace(f'{o:#x}',f'{v:#x}'); print(hex(o),c)
open(p,'w').write(s)
