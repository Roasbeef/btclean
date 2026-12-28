# Repair address sums whose shape differs on the new binary. A proof names `B + sum`; the goal has
# `B + other` with the same value. Only that shape change is edited, so no value changes.
# usage: autofix.py <tree> <lake log> [-w]
import re,sys,collections
root,log=sys.argv[1],open(sys.argv[2]).read(); write='-w' in sys.argv
def terms(text,base):
    out=[]
    for m in re.finditer(re.escape(base)+r' \+ ',text):
        i=m.end()
        if text[i]=='(':
            d=0
            for j in range(i,len(text)):
                d+={'(':1,')':-1}.get(text[j],0)
                if not d: break
            out.append(' '.join(text[i:j+1].split()))
        else:
            n=re.match(r'\d+(#64)?',text[i:])
            if n: out.append(n[0])
    return out
def val(t):
    t=t.replace('#64','')
    return eval(t,{'__builtins__':{}})%(1<<64) if re.fullmatch(r'[\d\s()+-]+',t) else None
blocks=re.split(r'^(?=error: |warning: |info: |✖ |✔ |⚠ |ℹ )',log,flags=re.M)
done=set(); n=collections.Counter()
for b in blocks:
    m=re.match(r'error: (\S+?\.lean):(\d+):\d+: Tactic `rewrite` failed: Did not find an occurrence of the pattern\s+(\S+) \+ (.*?)\s+in the target expression(.*)',b,re.S)
    if not m: continue
    f,line,base,pat,goal=m[1],int(m[2]),m[3],' '.join(m[4].split()),m[5]
    v=val(pat)
    if v is None: continue
    same={t for t in terms(goal,base) if val(t)==v and t!=pat}
    if len(same)!=1: n['no unique term']+=1; continue
    new=next(iter(same)); old=f'{base} + {pat}'
    src=open(f'{root}/{f}').read()
    if (f,old) in done: continue
    if src.count(old)==0: n['pattern not in source']+=1; continue
    done.add((f,old)); n['fixed']+=1; print(f.split('ISA/')[-1],line,':',old,'->',new)
    if write: open(f'{root}/{f}','w').write(src.replace(old,f'{base} + {new}'))
print(dict(n))
