import BtcLean.Impl.ISA.X86.EvalLegacyInputs
import BtcLean.Impl.ISA.X86.EvalLegacyMode
import BtcLean.Impl.ISA.X86.EvalLegacyPrepare

/-!
  # The first legacy hash choice on x86-64

  The two vector pointers, selected input and method argument are
  carried from SignatureHash entry. The saved method determines
  whether to consult the output vector at all.

  Checked claims:
  * The input comparison accepts the selected index.
  * Only SINGLE reaches the load of the output vector's end pointer.
  * The exact writes through the branch stay in the callee's frame.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

variable {i : Nat} {method : UInt8}

/-- The only further write after the prologue records the five-bit base type. -/
def maskedFrame (s : State) (sp : Word) (method : UInt8) : Memory :=
  storeLE 4 (saved s sp) (sp + 68) (baseType method)

/-- The masked copy also lies inside the callee's 792-byte frame. -/
theorem maskedFrame_frame (s : State) (sp : Word) (method : UInt8) :
    Scan.Framed s.mem (maskedFrame s sp method) sp 792 :=
  Scan.Framed.write (by decide) (saved_frame _ _)

/-- The checked path from entry to a branch destination. -/
structure AtChoice (p : Permissions) (base sp : Word) (s : State) (i : Nat)
    (method : UInt8) (t : State) (offset : Word) : Prop where
  /-- All retired instructions have checked decoding and access. -/
  path : CheckedTrace p s t
  /-- The checked branch selects this offset in the same image. -/
  pc : t.pc = base + offset
  /-- The thread base remains unchanged. -/
  tls : t.fsBase = s.fsBase
  /-- The memory includes all ten prologue writes and the masked method. -/
  stores : t.mem = maskedFrame s sp method
  /-- RSP addresses the first local. -/
  top : t.regs 4 = sp
  /-- The transaction and selected index are held in R15 and R14. -/
  args : t.regs 15 = s.regs 2 ∧ t.regs 14 = word i
  /-- RBX and R9 name the script and amount. -/
  refs : t.regs 3 = s.regs 6 ∧ t.regs 9 = s.regs 9

/-- The prologue and input loads lead to the mode branch for every
valid input. The full type determines whether to load the output count. -/
theorem select (code : Mapped base coreAMD64SignatureHash s.mem)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (pc : s.pc = base) (top : s.regs 4 = sp + 792)
    (idx : s.regs 1 = word i) (kind : s.regs 8 = method.toBitVec.zeroExtend 64)
    (version : readLE s.mem (s.regs 4 + 8) 8 = 0)
    (cache : readLE s.mem (s.regs 4 + 16) 8 = 0)
    (read : UserSpan p.readable sp 816) (write : UserSpan p.writable sp 792)
    (tls : UserSpan p.readable (s.fsBase + 40) 8)
    (away : DisjointRead sp 792 (s.fsBase + 40) 8)
    (header : UserSpan p.readable (s.regs 2) 40)
    (disjoint : DisjointRead sp 792 (s.regs 2) 40)
    (gap : (readLE s.mem (s.regs 2 + 8) 8).toNat = (readLE s.mem (s.regs 2) 8).toNat + 104 * n)
    (small : n ≤ 2 ^ 15) (valid : i < n) :
    ∃ t, AtChoice p base sp s i method t
      (if Script.Sighash.isSingle method.toUInt32 then 136 else 171) := by
  obtain ⟨a, path, next, seg, stores, rsp, tx, index, script, inv, ver, _, amount⟩ :=
    prepare code ex pc top idx (by omega) version cache read write tls away
  have frame : Scan.Framed s.mem a.mem sp 792 := stores.symm ▸ saved_frame _ _
  have vec : UserSpan p.readable (s.regs 2) 16 :=
    by simpa using header.field 0 16 (by decide)
  have first : DisjointRead sp 792 (s.regs 2) 8 :=
    by simpa using disjoint.field 0 8 (by decide)
  obtain ⟨_, b, loaded, pos, seg', keep, stack, body, j, bx, ptr, _, _⟩ :=
    inputs (f := a.flags) (fs := a.fsBase) (Eval.preserve path code ex) ex tx index inv ver vec
      (by erw [frame _ _ (disjoint.field 8 8 (by decide)), frame _ _ first]; exact gap) small valid
  rw [← next] at loaded
  have before : CheckedTrace p s b := path.trans loaded
  obtain ⟨_, t, step, target, thread, mem, stack', body', j', bx', ptr'⟩ :=
    mode (f := b.flags) (fs := b.fsBase) (Eval.preserve before code ex) ex (stack.trans rsp)
      (Spend.xSlot write (by decide)) (Spend.xSlot read (by decide))
      (by rw [keep, stores]; exact saved_method s sp kind)
  rw [← pos] at step
  rw [keep, stores] at mem
  exact ⟨t, before.trans step, target, thread.trans (seg'.trans seg), mem, stack',
    ⟨body'.trans body, j'.trans j⟩, ⟨bx'.trans (bx.trans script), ptr'.trans (ptr.trans amount)⟩⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
