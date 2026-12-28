# Resolve additive merge conflicts: lists keep both sides without repeats; other hunks keep the
# merged round's side, which only differ in form here.
import re,sys,subprocess,os
os.chdir(sys.argv[1])
for f in subprocess.check_output(['git','diff','--name-only','--diff-filter=U'],text=True).split():
    s=open(f).read(); listy=f in ('BtcLean.lean','Tests/AxiomAudit.lean','Verification/ISA/blocks.tsv')
    outside=set(re.sub(r'<<<<<<< .*?>>>>>>> [^\n]*\n','',s,flags=re.S).split('\n'))
    def sub(m):
        a,b=m[1].split('\n')[:-1],m[2].split('\n')[:-1]
        if listy or all(l.startswith('import ') for l in a+b if l):
            seen=outside|set(a); add=[l for l in b if l not in seen]
            print(f,'union',len(a),len(add),len(b)-len(add),'repeats dropped'); return ''.join(l+'\n' for l in a+add)
        print(f,'kept merged side:',a[:2],'over',b[:2]); return m[1]
    s=re.sub(r'<<<<<<< [^\n]*\n(.*?)=======\n(.*?)>>>>>>> [^\n]*\n',sub,s,flags=re.S)
    assert '<<<<<<<' not in s; open(f,'w').write(s)
    if f.endswith('blocks.tsv'):
        keys=[tuple(l.split('\t')[1:3]) for l in s.split('\n') if l and not l.startswith('#')]
        d={k for k in keys if keys.count(k)>1}; print('duplicate rows',sorted(d)[:5])
    subprocess.check_call(['git','add',f])
subprocess.check_call(['git','commit','-q','--no-edit'])
