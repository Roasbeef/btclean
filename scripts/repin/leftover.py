# Old btcd addresses that survived the translation, in any Lean file.
import re,glob,os,collections
W='/home/user/work/'; R=os.environ.get('NEW',W+'repin')+'/'
place={}
for a in ('riscv64','amd64'):
    d={}
    for l in open(W+f'refsn-{a}.tsv'):
        x=l.split('\t'); d[int(x[3],16)]=int(x[4],16)
    for l in open(W+f'extra-{a}.tsv'):
        k,v=l.split(); d.setdefault(int(k,16),int(v,16))
    place[a]={k:v for k,v in d.items() if k!=v}
new={v for d in place.values() for v in d.values()}
num=re.compile(r'(?<![\w.])(0x[0-9a-fA-F]+|\d{6,9})(?![\w.])')
hits=collections.defaultdict(list)
for f in glob.glob(R+'BtcLean/**/*.lean',recursive=True)+glob.glob(R+'Tests/**/*.lean',recursive=True)+glob.glob(R+'Verification/**/*.lean',recursive=True):
    if re.search(r'Images?(\.lean|/)|Core[A-Z]\w*\.lean|/Core|Goose|BlockCode',f): continue
    s=open(f).read()
    if re.search(r'core(RV64|AMD64)',s) and not re.search(r'btcd(RV64|AMD64)',s): continue
    for x in num.finditer(s):
        v=int(x[1],16) if x[1][:2]=='0x' else int(x[1])
        if v<0x200000 or v%4096==0 or (x[1][:2]!='0x' and v%1000==0): continue
        if (v in place['riscv64'] or v in place['amd64']) and v not in new: hits[f[len(R):]].append(x[1])
print(len(hits),'files',sum(map(len,hits.values())))
for f,h in sorted(hits.items()): print(' ',f.replace('BtcLean/Impl/ISA/',''),len(h),h[:4])
