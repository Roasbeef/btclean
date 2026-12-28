# Old and new value of every auipc in the covered RV64 functions: base, offset, old, new.
import subprocess,struct
W='/home/user/work/'
def load(p):
    o=subprocess.run(['readelf','-lW',p],capture_output=True,text=True).stdout
    segs=[[int(x,16) for x in (t[1],t[2],t[4])] for t in (l.split() for l in o.splitlines()) if t and t[0]=='LOAD']
    d=open(p,'rb').read()
    return lambda a,n: next((d[off+a-va:off+a-va+n] for off,va,fs in segs if va<=a and a+n<=va+fs),None)
A,B=load(W+'bin/pin/btcd-riscv64'),load(W+'bin/new26n/btcd-riscv64')
cov={int(l.split('\t')[2],16) for l in open(W+'covered.tsv') if l.startswith('RV64')}
out=[]
for l in open(W+'cmp-new26n-riscv64.tsv'):
    t=l.rstrip('\n').split('\t'); b,z,c,_,st=int(t[0],16),int(t[1]),int(t[2],16),t[3],t[4]
    if st!='moved' or not (b in cov or 'tramp' in t[5] or 'memmove' in t[5]): continue
    x,y=A(b,z),B(c,z); i=0
    while i+4<=z:
        w=struct.unpack_from('<I',x,i)[0]
        if w&3!=3: i+=2; continue
        if w&0x7f==0x17:
            f=lambda q,p:(p+i+((q&0xfffff000)^0x80000000)-0x80000000)&0xffffffffffffffff
            out.append((b,c,i,f(w,b),f(struct.unpack_from('<I',y,i)[0],c)))
        i+=4
open(W+'auipc.tsv','w').write(''.join('%#x\t%#x\t%d\t%#x\t%#x\n'%r for r in out)); print(len(out))
print([r for r in out if r[3]==533424][:3])
