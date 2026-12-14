import BtcLean.Impl.ISA.RV64.ExecuteParserSaved

/-!
  # The RV64 signature and key parser frame

  Checked claims:
  * A nonempty signature passes the last-byte bounds check.
  * The parser saves both original slice pointers and the link.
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

/-- The signature and key parser preserves its return link and both
pointers in the reached store order. -/
def encodingBegin (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 0) (r 1)
  let m := storeLE 8 m (sp + 88) (r 10)
  storeLE 8 m (sp + 112) (r 13)

/-- The linked prologue executes through both the stack guard and
last-byte check, reaching the argument spills at +64. -/
theorem encodingEnter (mapped :
    Mapped btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey m)
    (ex : TextAccess p btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (safe : DisjointRead sp 144
      btcdRV64ParseBaseSigAndPubkeyBase btcdRV64ParseBaseSigAndPubkey.size)
    (write : Span p.writable sp 144) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 80) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 80).toNat)
    (inside : (r 14 + -1).toNat < (r 14).toNat) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigAndPubkeyBase, r, m⟩ (fun t =>
      t.pc = btcdRV64ParseBaseSigAndPubkeyBase + 64 ∧ t.regs 2 = sp ∧
      t.regs 5 = r 14 + -1 ∧ VerifierArgs r t.regs ∧ t.mem = encodingBegin m sp r) := by
  rv_block mapped
  rw [stack]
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
  iterate 2
    rv_block saved
    simp only [BitVec.reduceAdd, store64]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  rv_block saved
  rw [ite_eq_right (by exact fun h => Nat.not_le.mpr inside (of_decide_eq_true h))]
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The bounded spills leave every disjoint read unchanged. -/
theorem encodingBegin_framed : Framed m (encodingBegin m sp r) sp 144 := by
  simp only [encodingBegin]
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.RV64.Execute
