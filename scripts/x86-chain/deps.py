import os,re,sys,subprocess
R='/home/user/btclean/'
imps={}
for d,_,fs in os.walk(R+'BtcLean'):
    for f in fs:
        if f.endswith('.lean'):
            p=os.path.join(d,f)
            m=p[len(R):-5].replace('/','.')
            imps[m]=[l.split()[1] for l in open(p) if l.startswith('import ')]
rev={}
for m,l in imps.items():
    for i in l: rev.setdefault(i,[]).append(m)
changed=subprocess.check_output('git ls-files -m -o --exclude-standard',shell=True,cwd=R,text=True).split()
todo=[c[:-5].replace('/','.') for c in changed if c.startswith('BtcLean/') and c.endswith('.lean')]
seen=set(todo)
while todo:
    m=todo.pop()
    for n in rev.get(m,[]):
        if n not in seen and n!='BtcLean': seen.add(n); todo.append(n)
print(' '.join(sorted(seen)))
