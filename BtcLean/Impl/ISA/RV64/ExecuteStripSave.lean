import BtcLean.Impl.ISA.RV64.ExecuteSigningSelect

/-!
  # The RV64 signing method calls the separator filter

  Checked claims:
  * The call uses the actual removal result and separator byte.
  * With sufficient stack, the nonempty script enters the tokenizer
    setup after saving its arguments and return link.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- On the ordinary branch the full script header and the sign-extended
0xab argument reach the separator filter unchanged. -/
theorem callStrip
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 116, r, m⟩ (fun t =>
      t.pc = btcdRV64RemoveOpcodeRawBase ∧ t.regs 1 = btcdRV64CalcSignatureHashBase + 124 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 13 = -85) := by
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The saved link, incoming script header and separator occupy these
five distinct fields. The pointer is stored twice. -/
def stripSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 0) (r 1)
  let m := storeLE 8 m (sp + 200) (r 10)
  let m := storeLE 1 m (sp + 224) (r 13)
  let m := storeLE 8 m (sp + 216) (r 12)
  let m := storeLE 8 m (sp + 208) (r 11)
  storeLE 8 m (sp + 200) (r 10)

/-- The filter stores the link and arguments within the 225 bytes
from the new stack pointer to the separator byte. -/
theorem stripSaved_frame : Framed m (stripSaved m sp r) sp 225 := by
  unfold stripSaved
  iterate 6 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The reached nonempty branch saves the argument fields while
keeping the live script header in registers for the tokenizer. -/
theorem stripSave
    (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (safe : DisjointRead sp 225 btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (write : Span p.writable sp 225) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 192) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2 + -64).toNat)
    (nonempty : r 11 ≠ 0) :
    CheckedArrives p ⟨btcdRV64RemoveOpcodeRawBase, r, m⟩ (fun t =>
      t.pc = btcdRV64RemoveOpcodeRawBase + 64 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.mem = stripSaved m sp r ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block saved
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block saved
  simp only [BitVec.reduceAdd, store64]
  apply frameStore saved safe write aligned (by decide) (by decide)
  intro first
  rv_block first
  rw [ite_eq_right (by simpa using nonempty)]
  rv_block first
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have next := first.afterStore 1 (r 13) (safe.storeField 224 1 (by decide))
  iterate 3
    rv_block next
    simp only [BitVec.reduceAdd, store64]
    apply frameStore next safe write aligned (by decide) (by decide)
    intro next
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
