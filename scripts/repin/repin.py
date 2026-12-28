# Translate btcd addresses and displacements in the Lean proofs to a new pair of binaries.
import re,glob,os,sys,bisect
from collections import defaultdict,Counter
W='/home/user/work/'; root=sys.argv[1]; write='-w' in sys.argv
M64=1<<64
cov=defaultdict(dict)
for l in open(W+'covered.tsv'):
    a,n,b,z,mod=l.rstrip('\n').split('\t'); cov[a][n]=(int(b,16),int(z))
T={}
for A,a in (('RV64','riscv64'),('AMD64','amd64')):
    fn={}; 
    for l in open(W+f'cmp-new26n-{a}.tsv'):
        t=l.rstrip('\n').split('\t')
        if t[0]!='0x0' and t[2]!='0x0': fn[int(t[0],16)]=(int(t[2],16),int(t[1]),t[4],t[5])
    an={int(x,16):int(y,16) for x,y in (l.split() for l in open(W+f'anonn-{a}.tsv'))}
    refs=defaultdict(list); sym={}
    for l in open(W+f'refsn-{a}.tsv'):
        t=l.split('\t'); refs[int(t[0],16)].append((int(t[2]),int(t[3],16),int(t[4],16))); sym[int(t[3],16)]=int(t[4],16)
    place=dict(an); place.update(sym); place.update({k:v[0] for k,v in fn.items()})
    place.update({k:v for k,v in sym.items() if 'tramp' in fn.get(k,(0,0,'',''))[3]})
    for k,v in (l.split() for l in open(W+f'extra-{a}.tsv')): place.setdefault(int(k,16),int(v,16))
    # An interface table is paired by its symbol, which is surer than pairing by use.
    place.update({int(k,16):int(v,16) for k,v in (l.split() for l in open(W+f'itab-{a}.tsv'))})
    covered={b for b,_ in cov[A].values()}
    # name -> (old,new) for each covered base
    bases={n:(b,place.get(b)) for n,(b,z) in cov[A].items()}
    lost=[n for n,(b,c) in bases.items() if c is None]
    T[A]=dict(fn=fn,place=place,refs=refs,bases=bases,covered=covered,sorted=sorted(fn))
    print(A,'covered bases without a new address:',lost)
ITAB={A:{int(k,16):int(v,16) for k,v in (l.split() for l in open(W+f'itab-{a}.tsv'))} for A,a in (('RV64','riscv64'),('AMD64','amd64'))}
def table(A):
    t=T[A]; m,q=(defaultdict(lambda: defaultdict(set)) for _ in range(2))   # old value -> new value -> functions
    def put(o,n,f,m=m): m[o%M64][n%M64].add(f)
    cb=[(n,b,c) for n,(b,c) in t['bases'].items() if c]
    for n,b,c in cb:
        put(b,c,n)
        for n2,b2,c2 in cb:
            if n2!=n and abs(b2-b)>=0x8000: put(b2-b,c2-c,(n,n2),q)
        for off,x,y in t['refs'].get(b,[]):
            put(x,y,n); put(x-b,y-c,n)
            for d in ((-4,0) if A=='RV64' else (4,5,8,0)): put(x-b-off-d,y-c-off-d,n)
    hi=defaultdict(lambda: defaultdict(set))
    if A=='RV64':
        byb={b:n for n,b,c in cb}
        for l in open(W+'auipc.tsv'):
            t_=l.split('\t'); b,c,off,x,y=(int(v,0) for v in t_)
            if b not in byb: continue
            n=byb[b]; put(x,y,n,hi); put(x-b,y-c,n,hi); put(x-b-off,y-c-off,n,hi)
    t['hi']=hi
    return m,q
TB={A:table(A) for A in T}
# Pointers stored in the data the proofs load (type descriptors, interface tables): pair old and new words.
import subprocess,struct
def load(p):
    o=subprocess.run(['readelf','-lW',p],capture_output=True,text=True).stdout
    segs=[[int(x,16) for x in (t[1],t[2],t[4])] for t in (l.split() for l in o.splitlines()) if t and t[0]=='LOAD']
    d=open(p,'rb').read()
    return lambda a,n: next((d[off+a-va:off+a-va+n] for off,va,fs in segs if va<=a and a+n<=va+fs),None)
for A,a_ in (('RV64','riscv64'),('AMD64','amd64')):
    P,N=load(W+f'bin/pin/btcd-{a_}'),load(W+f'bin/new26n/btcd-{a_}')
    for n,(b,c) in T[A]['bases'].items():
        z=cov[A][n][1]
        if not c or not z or z>4096: continue
        x,y=P(b,z),N(c,z)
        if x is None or y is None: continue
        for i in range(0,z-7,8):
            p,q=struct.unpack_from('<Q',x,i)[0],struct.unpack_from('<Q',y,i)[0]
            if p!=q and 0x10000<=p<0x4000000 and 0x10000<=q<0x4000000:
                TB[A][0][p][q].add(n); T[A]['place'].setdefault(p,q)
HASH=re.compile(r'fips140|crypto/sha|ripemd160|scriptcrypto|chainhash')
def code_address(A,v):
    # An absolute address inside a function that only moved.
    t=T[A]; i=bisect.bisect_right(t['sorted'],v)-1
    if i<0: return None
    b=t['sorted'][i]; n,z,st,name=t['fn'][b]
    if v<b+z and st=='moved' and 'tramp' not in name: return n+v-b
def interior(A,v,go=False):
    t=T[A]; i=bisect.bisect_right(t['sorted'],v)-1
    if i<0: return None
    b=t['sorted'][i]; n,z,st,name=t['fn'][b]
    # The hash proofs on x86-64 cut their functions into pieces and name addresses inside them.
    if v<b+z and st=='moved' and (b in t['covered'] or go and HASH.search(name)): return n+v-b
imp=re.compile(r'^(?:public )?import (\S+)',re.M)
src={}
for f in glob.glob(root+'/BtcLean/Impl/ISA/**/*.lean',recursive=True)+glob.glob(root+'/Verification/ISA/**/*.lean',recursive=True)+glob.glob(root+'/Tests/**/*.lean',recursive=True):
    src[os.path.relpath(f,root)[:-5].replace('/','.')]=(f,open(f).read())
# Only the extractor's own output is left to the extractor; a hand-written module named Images is translated.
gen=set(re.findall(r'"\.\./\.\./(BtcLean/[\w/]+)\.lean"',open(root+'/Verification/ISA/main.go').read()))
HAND_CORE={'CoreNumberImages','CoreNumberTables','CoreThrowImages','CoreVectorCopyImage'}
images={m for m in src if m.replace('.','/') in gen or '.BlockImages.' in m or m.split('.')[-1] in HAND_CORE}
def closure():
    memo={}
    def go(m):
        if m in memo: return memo[m]
        memo[m]=frozenset()
        s=set()
        if m in src:
            x=src[m][1]
            s|={'RV64'} if 'btcdRV64' in x and m not in images else set()
            s|={'AMD64'} if 'btcdAMD64' in x and m not in images else set()
            s|={'core'} if re.search(r'core(RV64|AMD64)',x) and m not in images else set()
            for i in imp.findall(x): s|=go(i)
        memo[m]=frozenset(s); return memo[m]
    sys.setrecursionlimit(100000)
    return {m:go(m) for m in src}
CL=closure()
# Which client uses a module, through the modules that import it. A module of Core must keep its numbers.
NAMES_B=re.compile(r'btcd(RV64|AMD64)'); NAMES_C=re.compile(r'core(RV64|AMD64)')
own_={m:(bool(NAMES_B.search(x)),bool(NAMES_C.search(x))) for m,(f,x) in src.items()}
users=defaultdict(set)
for m,(f,x) in src.items():
    for i in imp.findall(x): users[i].add(m)
def used_by(m):
    seen,todo,b,c=set(),[m],False,False
    while todo:
        for u in users[todo.pop()]:
            if u in seen: continue
            seen.add(u); ub,uc=own_[u]
            b|=ub and not uc; c|=uc and not ub
            if not (ub or uc): todo.append(u)
    return b,c
def of_core(m):
    b,c=own_[m]
    if b: return False
    if c: return True
    ub,uc=used_by(m)
    return uc or (not ub and 'core' in CL[m])
CORE_SKIPPED=[]
# Numbers that coincide with an old displacement: stack sizes and a block height.
DENY={91880,65728,67808}
split=re.compile(r'(?<![\w.])(0x[0-9a-f]+|\d+)(#64)? \+ (\()?(-?)(0x[0-9a-f]+|\d+)(#64)?(?(3)\))(?![\w.])')
num=re.compile(r'(?<![\w.])(0x[0-9a-fA-F]+|\d{5,20})(?![\w.])')
st=Counter(); files=defaultdict(Counter); amb=[]; un=[]
for m,(f,s) in src.items():
    if m in images or '.Core' in m or re.search(r'\.RV64\.Go[A-Z]\w*\.',m): continue
    if '.Go' not in m and of_core(m): CORE_SKIPPED.append(m); continue
    arch='RV64' if '.RV64.' in m else 'AMD64' if '.X86.' in m else None
    own=bool(re.search(r'btcd(RV64|AMD64)',s)); cl=CL[m]
    if arch is None:
        arch='RV64' if 'btcdRV64' in s else 'AMD64' if 'btcdAMD64' in s else None
    # A module that names no image can still hold addresses: then its users say which client it serves.
    if arch is None or arch not in cl and '.Go' not in m and used_by(m)!=(True,False): continue
    strict=not own and '.Go' not in m and 'core' in cl
    if strict and re.search(r'\.(Core|Eval|Verify|Interpreter|GetOp|StackCopy|Secp)\w*$',m): continue
    orig=set(num.findall(s))
    names=set(re.findall(r'btcd'+arch+r'(\w+?)(?:Base)?\b',s))
    if arch=='RV64':
        def fix(x):
            hi,lo=int(x[1],0),int(x[5],0)*(-1 if x[4] else 1)
            if hi<4096 or not -2048<=lo<2048: return x[0]
            if hi%4096:
                hs=T[arch]['hi'].get(hi); 
                if not hs: return x[0]
                hs={k:g for k,g in hs.items() if g&names} or hs
                ts=TB[arch][0].get((hi+lo)%M64) or {}
                ps={(h,n-h) for h,g in hs.items() for n,g2 in ts.items() if g&g2 and -2048<=n-h<2048}
                if len(ps)!=1: st['page split unresolved']+=1; amb.append((m,x[0])); return x[0]
                h,l=next(iter(ps)); st['page split']+=1; files[m][arch]+=1
                f=lambda v,t: hex(v) if t.startswith('0x') else str(v)
                return f"{f(h,x[1])}{x[2] or ''} + {x[3] or ''}{'-' if l<0 else ''}{f(abs(l),x[5])}{x[6] or ''}{')' if x[3] else ''}"
            c=TB[arch][0].get((hi+lo)%M64)
            if c: c={k:g for k,g in c.items() if g&names} or c
            if not c: st['split unmatched']+=1; return x[0]
            if len(c)>1: st['split ambiguous']+=1; amb.append((m,x[0])); return x[0]
            n=next(iter(c)); h=(n+2048)&~4095; l=n-h
            if h>>63: st['split sign']+=1; return x[0]
            st['split']+=1; files[m][arch]+=1
            f=lambda v,t: hex(v) if t.startswith('0x') else str(v)
            low=f(abs(l),x[5]) if not (x[5].startswith('0x') and l<0) else hex(-l)
            return f"{f(h,x[1])}{x[2] or ''} + {x[3] or ''}{'-' if l<0 else ''}{low}{x[6] or ''}{')' if x[3] else ''}"
        t0=s; s=split.sub(fix,s); mod_=s!=t0
    else: mod_=False
    out=[]; last=0
    for x in num.finditer(s):
        t=x[1]; v=int(t,16 if t[:2]=='0x' else 10)
        if v<0x1000 or strict and (min(v,(-v)%M64)<0x10000 or v%4096==0 or v%1000==0): continue
        if v in DENY: continue
        neg=s[max(0,x.start()-1):x.start()]=='-'
        key=(-v)%M64 if neg else v
        m1,q1=TB[arch]; n=None; round_=v%4096==0 or (not t.startswith('0x') and v%1000==0)
        # A bare hex literal in the text segment is an address, not a displacement.
        bare=t.startswith('0x') and not neg and v>=0x100000 and not re.search(r'\+ \(?$',s[max(0,x.start()-4):x.start()]) and not re.match(r'(#64)?\)? \+ ',s[x.end():x.end()+8])
        direct=code_address(arch,v) if bare and not round_ and v&0xffff!=0xffff else None
        if direct is None and bare: direct=ITAB[arch].get(v)
        c={direct:{'direct'}} if direct is not None else m1.get(key)
        if c and direct is None:
            c2={k:g for k,g in c.items() if g&names}
            if c2: c=c2
            elif round_: c=None
        if not c:
            c=q1.get(key)
            if c:
                c2={k:g for k,g in c.items() if any(x in names and y in names for x,y in g)}
                if c2: c=c2
                elif round_ or v<0x10000: c=None
        if c:
            if len(c)==1: n=next(iter(c))
            else: amb.append((m,t)); st['ambiguous']+=1; continue
        elif not neg:
            c=T[arch]['hi'].get(v) if arch=='RV64' else None
            if c:
                c={k:g for k,g in c.items() if g&names} or (c if not round_ else {})
                if len(c)==1: n=next(iter(c)); st['page']+=1
            if n is None and not round_: n=interior(arch,v,'.Go' in m)
            # An address inside a data image, or one that the old code refers to.
            if n is None and v>=0x100000:
                hit={c+v-b for nm,(b,c) in T[arch]['bases'].items() if c and b<v<b+cov[arch][nm][1]}
                if len(hit)==1: n=next(iter(hit))
            if n is None and not round_ and v>=0x100000 and t in orig: n=T[arch]['place'].get(v)
        if n is None:
            hi=0xd00000 if arch=='RV64' else 0x3000000
            if t in orig and 0x10000<=min(v,(-v)%M64)<hi and own and not re.search(r'(maxHeartbeats|maxRecDepth|heartbeats)\s*$',s[max(0,x.start()-30):x.start()]):
                un.append((m,t,s[max(0,x.start()-40):x.end()+12].replace('\n',' '))); st['unmatched']+=1
            continue
        if v<0x8000 : st['small skipped']+=1; continue
        if re.search(r'(maxHeartbeats|maxRecDepth)\s*$',s[max(0,x.start()-30):x.start()]): continue
        # A small hex literal that is not itself an address is a region a proof chose.
        if t.startswith('0x') and v<0x100000 and not neg and (T[arch]['place'].get(v) or interior(arch,v))!=n and not re.search(r'\+ \(?$',s[max(0,x.start()-4):x.start()]): st['region kept']+=1; continue
        if neg: n=(-n)%M64
        if (n>M64//2)!=(v>M64//2): amb.append((m,t)); st['sign']+=1; continue
        r=hex(n) if t.startswith('0x') else str(n)
        if r==t: st['same']+=1; continue
        out+=[s[last:x.start()],r]; last=x.end(); st['translated']+=1; files[m][arch]+=1
    if (out or mod_) and write:
        open(f,'w').write(''.join(out)+s[last:])
print(dict(st),'files changed',len(files))
print('ambiguous files',len({a for a,_ in amb}),amb[:12])
print('unmatched files',len({a[0] for a in un}))
u=Counter(x[1] for x in un)
print(u.most_common(25))
import random; random.seed(1)
for x in random.sample(un,min(30,len(un))): print('  ',x)
open(W+'core-skipped.txt','w').write(chr(10).join(sorted(CORE_SKIPPED)))
