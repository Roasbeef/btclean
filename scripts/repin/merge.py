import os
NEW=os.environ.get('NEW','/home/user/work/repin'); OLD=os.environ.get('OLD','/home/user/btclean')
# The linker now uses one concatstring4 trampoline where it used two. Keep one image.
import re,glob
root=NEW+'/'
p=root+'Verification/ISA/main.go'; s=open(p).read()
s=s.replace('\t"runtime.concatstring4-tramp1",\n}','}',1) if '\t"runtime.concatstring4-tramp1",\n}' in s else s.replace('\t"runtime.concatstring4-tramp1",\n\t"runtime.mapaccess2_faststr','\t"runtime.mapaccess2_faststr',1)
s=re.sub(r'\tcase "runtime\.concatstring4-tramp1":\n\t\tdst, suffix = conditional, "ConcatString4Tramp0"\n','',s)
open(p,'w').write(s)
p=root+'BtcLean/Impl/ISA/RV64/LoopImage.lean'; s=open(p).read()
s=s.replace('    (btcdRV64ConcatString4Tramp0Base, btcdRV64ConcatString4Tramp0),\n',''); open(p,'w').write(s)
n=0
for f in glob.glob(root+'BtcLean/**/*.lean',recursive=True)+glob.glob(root+'Verification/**/*.lean',recursive=True)+glob.glob(root+'Tests/**/*.lean',recursive=True):
    s=open(f).read()
    # A list that named both trampolines must name the one once, or its images overlap.
    if '(btcdRV64ConcatString4TrampolineBase, btcdRV64ConcatString4Trampoline),' in s:
        s2=s.replace('    (btcdRV64ConcatString4Tramp0Base, btcdRV64ConcatString4Tramp0),\n','')
        if s2!=s: open(f,'w').write(s2); n+=1; s=s2
    u=s.replace('btcdRV64ConcatString4Tramp0','btcdRV64ConcatString4Trampoline')
    if u!=s: open(f,'w').write(u); n+=1
print('files',n)
