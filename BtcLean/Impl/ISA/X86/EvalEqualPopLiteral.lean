import BtcLean.Impl.ISA.X86.EvalEqualTest

/-!
  # The first x86-64 comparison operand release

  The caller has four live headers and both array bounds in
  registers. The first pop removes the commitment in slot three.

  Checked claims:
  * The linked handler decrements the occupied end and calls sized
    delete on the commitment, preserving the byte in R13B.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}

/-- Memory after the end update and link push for a sized delete. -/
def popped (m : Memory) (sp stack finish link : Word) :=
  storeLE 8 (storeLE 8 m (stack + 8) finish) (sp - 8) link

/-- The actual delete arguments, live register and pushed link. -/
def AtDelete (m : Memory) (r : Nat → Word) (sp fs stack finish ptr link : Word)
    (saved : Nat) (t : State) : Prop :=
  t.pc = coreAMD64SizedDeleteBase ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
    t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
    t.regs saved = stack ∧ t.regs 7 = ptr ∧ t.regs 6 = 20 ∧
    t.mem = popped m sp stack finish link

private def firstPop := isa_region coreAMD64EvalScript 17771 45

/-- The literal pop through the first delete call. -/
def literalCode := firstPop.val

/-- All 45 bytes begin at the rejoin from the comparison. -/
theorem literal_eq : literalCode = region coreAMD64EvalScript 17771 45 := firstPop.property

/-- The linked pop consumes the commitment, preserving the equality
bit in R13 and saving the stack object in R15 before the call. -/
theorem popLiteral (mapped : Mapped base literalCode m)
    (ex : UserSpan p.executable base literalCode.size)
    (site : base = coreAMD64EvalScriptBase + 17771)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (last : r 3 = array + 96) (first : r 14 = array)
    (arg : readLE m (sp + 160#64) 8 = stack)
    (item : Output.Header m (array + 72#64) right (right + 20) (right + 20))
    (nonnull : right ≠ 0)
    (frame : UserSpan p.readable sp 1848)
    (write : UserSpan p.writable stack 24) (slots : UserSpan p.readable array 96)
    (apart : DisjointRead stack 24 array 96)
    (save : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩
      (AtDelete m r sp fs stack (array + 72) right (coreAMD64EvalScriptBase + 17816) 15) := by
  x86_block mapped
  rw [last, first, ite_eq_right (by simp)]
  x86_block mapped
  simp only [last, bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, arg]
  refine ⟨Spend.xSlot frame (by decide), slots.field 72 8 (by decide),
    write.field 8 8 (by decide), ?_⟩
  erw [item.1]
  have kept := Eval.mapStore (v := array + 72#64) mapped ex (write.field 8 8 (by decide))
  x86_block kept
  rw [ite_eq_right (by simpa using nonnull)]
  x86_block kept
  have gap := (apart.storeField 8 8 (by decide)).field 88 8 (by decide)
  have cap := item.2.2
  simp only [last, top, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at cap ⊢
  erw [gap.read_store, cap]
  rw [BitVec.add_comm right (20 : Word), BitVec.add_sub_cancel]
  subst base
  exact ⟨slots.field 88 8 (by decide), save, show coreAMD64SizedDeleteBase.toNat < 2 ^ 47 from
    by decide, _, .refl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
