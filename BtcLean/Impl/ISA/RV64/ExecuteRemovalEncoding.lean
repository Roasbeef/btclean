import BtcLean.Impl.ISA.RV64.ExecuteRemovalCall

/-!
  # The first RV64 signature removal call

  The linked helper saves the three program header words and the
  signature pointer above its 56-byte frame, then passes the
  complete original payload to pushEncoding.

  Checked claims:
  * The real stack check, ordered spills and JAL reach the linked
    encoder with the original signature length and capacity.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- The removal helper saves its link and both slice pointers,
including the locking script length and capacity. -/
def removeSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 0) (r 1)
  let m := storeLE 8 m (sp + 88) (r 13)
  let m := storeLE 8 m (sp + 80) (r 12)
  let m := storeLE 8 m (sp + 72) (r 11)
  storeLE 8 m (sp + 64) (r 10)

/-- The linked helper calls pushEncoding with the original signature
slice and link +68 when the incoming stack has sufficient room. -/
theorem removeEncode (mapped : Mapped btcdRV64RemoveSignatureBase btcdRV64RemoveSignature m)
    (ex : TextAccess p btcdRV64RemoveSignatureBase btcdRV64RemoveSignature.size)
    (safe : DisjointRead sp 96 btcdRV64RemoveSignatureBase btcdRV64RemoveSignature.size)
    (write : Span p.writable sp 96) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 56) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) :
    CheckedArrives p ⟨btcdRV64RemoveSignatureBase, r, m⟩ (fun t =>
      t.pc = btcdRV64PushEncodingBase ∧ t.regs 1 = btcdRV64RemoveSignatureBase + 68 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 13 ∧ t.regs 11 = r 14 ∧
      t.regs 12 = r 15 ∧ t.mem = removeSaved m sp r) := by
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
  iterate 4
    rv_block saved
    simp only [BitVec.reduceAdd, store64]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  rv_block saved
  exact ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl⟩

/-- Only the first 96 bytes starting at the new stack pointer can change. -/
theorem removeSaved_frame : Framed m (removeSaved m sp r) sp 96 := by
  unfold removeSaved
  iterate 5 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.RV64.Execute
