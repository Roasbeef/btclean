# register finished modules: land.py  (untracked/changed new files under X86/Chain are found by git)
import subprocess,re,sys
R='/home/user/btclean/'
out=subprocess.run(['git','ls-files','--others','--exclude-standard','BtcLean'],cwd=R,capture_output=True,text=True).stdout.split()
mods=sorted(f[:-5].replace('/','.') for f in out if f.endswith('.lean') and '/X86/Chain/' in f)
s=open(R+'BtcLean.lean').read().split('\n')
anchor='import BtcLean.Impl.ISA.X86.Chain.CheckBlock'
i=s.index(anchor)
j=i
while s[j].startswith('import BtcLean.Impl.ISA.X86.Chain.'): j+=1
blk=set(s[i:j])
new=[m for m in mods if 'import '+m not in s]
blk|={'import '+m for m in new}
s[i:j]=sorted(blk)
open(R+'BtcLean.lean','w').write('\n'.join(s))
print('new imports',len(new)); print(' '.join(new))
