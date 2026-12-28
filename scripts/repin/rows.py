import os
NEW=os.environ.get('NEW','/home/user/work/repin'); OLD=os.environ.get('OLD','/home/user/btclean')
# Move the btcd data rows of blocks.tsv, which name literal addresses, to the new binaries.
import subprocess
W='/home/user/work/'; p=NEW+'/Verification/ISA/blocks.tsv'
def loader(path):
    o=subprocess.run(['readelf','-lW',path],capture_output=True,text=True).stdout
    segs=[[int(x,16) for x in (t[1],t[2],t[4],t[5])] for t in (l.split() for l in o.splitlines()) if t and t[0]=='LOAD']
    d=open(path,'rb').read()
    def rd(a,n):
        for off,va,fs,ms in segs:
            if va<=a and a+n<=va+ms: return (d[off+a-va:off+min(a-va+n,fs)] if a-va<fs else b'').ljust(n,b'\0')
    return rd
M={}
for t,a in (('btcdRV64','riscv64'),('btcdAMD64','amd64')):
    place={}
    for l in open(W+f'refsn-{a}.tsv'):
        x=l.split('\t'); place[int(x[3],16)]=int(x[4],16)
    place.update({int(x,16):int(y,16) for x,y in (l.split() for l in open(W+f'anonn-{a}.tsv'))})
    for k,v in (l.split() for l in open(W+f'extra-{a}.tsv')): place.setdefault(int(k,16),int(v,16))
    M[t]=(place,loader(W+f'bin/pin/btcd-{a}'),loader(W+f'bin/new26n/btcd-{a}'))
out=[];n=0;bad=[]
for l in open(p).read().split('\n'):
    c=l.split('\t')
    if len(c)>5 and c[1] in M and c[4]!='-':
        place,P,N=M[c[1]]; o=int(c[4],16); z=int(c[5]) if c[5]!='-' else 0; new=place.get(o)
        if new is None: bad.append((c[1],c[2],c[4],'no address'))
        else:
            x,y=P(o,z),N(new,z)
            diff=sum(1 for i in range(0,z) if x[i]!=y[i]) if x is not None and y is not None else None
            bad.append((c[1],c[2],c[4],hex(new),z,diff)) if diff is None or diff*4>z else None
            c[4]=hex(new); n+=1; l='\t'.join(c)
    out.append(l)
open(p,'w').write('\n'.join(out))
print('rows moved',n,'to check',len(bad))
for b in bad: print('  ',b)

# The pool of constants gained one inside the limits of RV64.
s=open(p).read()
s,k=__import__('re').subn(r'(BtcdSanityRV64\tbtcdRV64\tLimits\t-\t0x5e2ae8\t)1192',r'\g<1>1200',s)
assert k==1,'limits row'
open(p,'w').write(s)
