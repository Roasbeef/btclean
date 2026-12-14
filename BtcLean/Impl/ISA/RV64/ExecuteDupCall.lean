import BtcLean.Impl.ISA.RV64.ExecuteDupSelect

/-!
  # The RV64 dispatcher call to DupN

  The first twenty bytes of caller space hold the link and outgoing
  arguments. DupN writes its two arguments without changing that link.

  Checked claims:
  * Restoring the callee frame gives the dispatcher stack pointer.
  * The linked one-item append preserves the original dispatcher link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}

/-- The callee stack pointer lies 136 bytes below the dispatcher. -/
def dupBase (sp : Word) : Word := sp + (-136)

/-- The saved dispatcher link lies immediately above the DupN frame. -/
theorem dupTop (sp : Word) : dupBase sp + 136 = sp := by
  rw [dupBase, BitVec.add_assoc]
  exact BitVec.add_zero sp

/-- Extra memory for reading the old header and making a DupN call
from a dispatcher whose stack pointer is sp. -/
structure DupFrame (p : Permissions) (sp vm main : Word) (n : Nat) : Prop where
  /-- The helper may reload its saved link. -/
  link : DataAccess p.readable (dupBase sp) 8
  /-- The helper may write its frame and arguments. -/
  write : Span p.writable (dupBase sp) 156
  /-- The engine misses the spills. -/
  clear : DisjointRead (dupBase sp) 156 vm 440
  /-- The slice array misses the spills. -/
  away : DisjointRead (dupBase sp) 156 main (24 * n)
  /-- The write barrier flag survives the spills. -/
  flag : DisjointRead (dupBase sp) 156 btcdRV64Barrier 4
  /-- DupN may read the slice array. -/
  items : Span p.readable main (24 * n)

/-- The callee and dispatcher spill stores before the append. -/
def beforeDup (m : Memory) (sp link data vm : Word) : Memory :=
  dupSpills (dispatchStores m sp link data) (dupBase sp)
    (btcdRV64DispatchOpcodeBase + 1378) (vm + 288)

/-- The two sets of spills and four append stores leave the original
dispatcher return address at its own frame base. -/
theorem dupLink (h : PushStack p sp vm main d n) (m : Memory) (ra data value len cap : Word) :
    readLE (StackPush.write (beforeDup m sp ra data vm) vm main d value len cap) sp 8 = ra := by
  have keep := StackPush.read ((h.clear.flip.storeField 296 8 (by decide)).field 0 8
    (by decide)) (h.slot.2.2.1.flip.field 0 8 (by decide)) (beforeDup m sp ra data vm) value len cap
  have link := (dupSpills_links (dispatchStores m sp ra data) (dupBase sp)
    (btcdRV64DispatchOpcodeBase + 1378) (vm + 288)).2
  rw [dupTop] at link
  rw [BitVec.add_zero] at keep
  rw [keep, beforeDup, link]
  suffices readLE (dispatchStores m sp ra data) (sp + 0) 8 = ra by simpa using this
  simp (disch := decide) only [dispatchStores, DisjointRead.read_field]
  exact Scan.read_eight ..

end BtcLean.Impl.ISA.RV64.Execute
