import os
NEW=os.environ.get('NEW','/home/user/work/repin'); OLD=os.environ.get('OLD','/home/user/btclean')
# Hand edits: two proofs write an address sum whose shape changed with the new displacements.
root=NEW+'/BtcLean/Impl/ISA/RV64/'
def edit(f, old, new):
    s=open(root+f).read(); assert s.count(old)==1,(f,old); open(root+f,'w').write(s.replace(old,new))
edit('PickBlocks.lean','show here + 2422246#64 + 866#64 =','show here + 2483552#64 =')
edit('WireFastBlocks.lean','have at_ : here + 4688976#64 =','have at_ : here + (112#64 + (4689920 + -1056)) =')
edit('WireFastBlocks.lean','have at_ : here + (218#64 + (4689920 + 606)) =','have at_ : here + 4690744#64 =')

# WriteTxOut uses one channel address from two sites whose sums now differ.
edit('WireWrapCode.lean','''/-- The instructions name the element type of the slice by its distance. -/
private theorem output_type''','''/-- The arm that sends names the channel by its own distance. -/
private theorem output_send : btcdRV64WriteTxOutBase + (140#64 + (8220672 + -172)) =
    btcdRV64BinarySerializer := by
  decide

/-- The instructions name the element type of the slice by its distance. -/
private theorem output_type''')
edit('WireWrapCode.lean','wrap_arm output_cell btcdRV64WriteTxOutDeferBase','wrap_arm output_send btcdRV64WriteTxOutDeferBase')

# The one trampoline jump backwards, whose split displacement the translator does not read.
edit('BufferBytes.lean','(-1892352 + -1056)','(-1900544 + -1424)')

# The boxed values of the btcd limit messages on x86-64 were laid out anew, from 0xb062e1 up, so no
# address of the old range maps to its start. Every use names the whole range.
import glob,re
for f in glob.glob(NEW+'/BtcLean/Impl/ISA/X86/Chain/**/*.lean',recursive=True):
    s=open(f).read()
    if '0xaf8000#64' in s: open(f,'w').write(s.replace('0xaf8000#64','0xb062c8#64'))

# A type descriptor the printing proofs name; the module is shared, so the translator kept it.
edit('Chain/Go/Printable.lean','0x4a19c0','0x4b2160') if (root and open(root+'Chain/Go/Printable.lean').read().count('0x4a19c0')==1) else None
# connectBestChain grew by 22 bytes before its two log lines. Their block moved as a whole, so every
# address in it is the old one shifted by the same amount (old 0x2deca0 is new 0x2e13f4).
p=root+'Chain/BtcdConnectLogs.lean'; s=open(p).read()
old=open(OLD+'/BtcLean/Impl/ISA/RV64/Chain/BtcdConnectLogs.lean').read()
hexa=re.compile(r'0x2[de][0-9a-f]{4}\b')
was,now=hexa.findall(old),hexa.findall(s)
assert len(was)==len(now)
it=iter(was)
s=hexa.sub(lambda m: hex(int(next(it),16)-0x2deca0+0x2e13f4),s)
open(p,'w').write(s)
# A new constant sits inside the table of limits, which is 8 bytes longer.
for f in glob.glob(root+'**/*.lean',recursive=True):
    s=open(f).read()
    t=re.sub(r'(0x5e2ae8#64|6171368#64|btcdRV64LimitsBase), 1192\b',r'\1, 1200',s)
    if t!=s: open(f,'w').write(t)

# Modules both clients import, so the translator leaves them alone; these are btcd's Go variables.
for f,pairs in (('X86/CloneTables.lean',(('0x798560','0x79b580'),)),
        ('X86/ModelHashes.lean',(('0xfd59bf','0xfeabbf'),('0xfd59c6','0xfeabc6'))),
        ('RV64/ModelHashes.lean',(('0xa9b7d3','0xaab9f3'),)),
        ('X86/ModelKeeper.lean',(('0xfd5ef0','0xfeb0f0'),))):
    s=open(NEW+'/BtcLean/Impl/ISA/'+f).read()
    for a,b in pairs:
        assert a in s or b in s,(f,a); s=s.replace(a,b)
    open(NEW+'/BtcLean/Impl/ISA/'+f,'w').write(s)

# The barrier flag is reached by a differently split page offset.
edit('MethodTuckBlocks.lean','have flag : here + 8208496#64 = btcdRV64Barrier',
    'have flag : here + (182#64 + (8208384 + 18446744073709551546#64)) = btcdRV64Barrier')
