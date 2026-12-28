import os
NEW=os.environ.get('NEW','/home/user/work/repin'); OLD=os.environ.get('OLD','/home/user/btclean')
# Collect every btcd address and code image that the Lean modules bind.
import re,glob,sys
root=OLD+'/BtcLean/Impl/ISA/'
rows={}; sizes={}
for f in sorted(glob.glob(root+'*Images*.lean')+glob.glob(root+'BlockImages/*.lean')):
    s=open(f).read(); mod=f[len(root):-5]
    for m in re.finditer(r'^def btcd(RV64|AMD64)(\w*?)Base : BitVec 64 :=\s*(0x[0-9a-f]+)',s,re.M):
        rows[(m[1],m[2])]=[int(m[3],16),0,mod]
    for m in re.finditer(r'^def btcd(RV64|AMD64)(\w*) : Array \(BitVec 8\) := #\[(.*?)\]',s,re.M|re.S):
        sizes[(m[1],m[2])]=m[3].count('0x')
miss=[k for k in sizes if k not in rows]
for k,v in sizes.items():
    if k in rows: rows[k][1]=v
with open('/home/user/work/covered.tsv','w') as o:
    for (a,n),(b,z,mod) in sorted(rows.items()): o.write(f'{a}\t{n}\t{b:#x}\t{z}\t{mod}\n')
print(len(rows),len(sizes),miss[:10], sum(1 for r in rows.values() if r[1]==0))
