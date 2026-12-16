import BtcLean.Impl.ISA.X86.EvalCheckerPublish

/-!
  # Publishing a true CHECKSIG result on x86-64

  Updating the item and stack ends exposes the newly occupied slot.

  Checked claims:
  * The checked opcode rejoins the stack bound test with the correct memory.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

variable {stack : Word}

/-- After publishing the one-byte item, CHECKSIG resumes the ordinary
stack depth check with one more slot occupied. -/
theorem publishTrue {slot ptr : Word}
    (mapped : Mapped base publishCode m)
    (site : base = coreAMD64EvalScriptBase + 13980)
    (ex : UserSpan p.executable base publishCode.size)
    (bp : r 5 = sp + 1840)
    (atSlot : r 3 = slot) (dst : r 1 = ptr) (len : r 13 = 1)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (head : readLE m (stack + 8) 8 = slot)
    (opcode : readLE m (sp + 180#64) 4 = 172)
    (access : UserSpan p.readable sp 1848)
    (read : UserSpan p.readable stack 24) (write : UserSpan p.writable stack 24)
    (fill : UserSpan p.writable slot 24)
    (away : DisjointRead slot 24 sp 1848) (other : DisjointRead slot 24 stack 24)
    (outside : DisjointRead stack 24 sp 1848) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ fun t =>
      t.pc = coreAMD64EvalScriptBase + 638 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧
      t.mem = Equal.published m slot ptr stack 1 := by
  x86_block mapped
  simp only [bp, atSlot, dst, len, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have item := fill.field 8 8 (by decide)
  refine ⟨Spend.xSlot access (by decide), item, ?_⟩
  have a := Eval.mapStore (v := ptr + 1) mapped ex item
  x86_block a
  simp only [arg, zeroAdd]
  have sep : DisjointRead (slot + 8#64) 8 (stack + 8) 8 :=
    (other.storeField 8 8 (by decide)).field 8 8 (by decide)
  rw [sep.read_store, head]
  have main := write.field 8 8 (by decide)
  refine ⟨⟨read.field 8 8 (by decide), main⟩, ?_⟩
  have b := Eval.mapStore (v := slot + 24) a ex main
  x86_block b
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have gap : DisjointRead (stack + 8#64) 8 (sp + 180#64) 4 :=
    (outside.storeField 8 8 (by decide)).field 180 4 (by decide)
  rw [gap.read_store, ((away.storeField 8 8 (by decide)).field 180 4 (by decide)).read_store,
    opcode]
  subst base
  exact ⟨Spend.xSlot access (by decide),
    show (coreAMD64EvalScriptBase + 638).toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, rfl, bp, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
