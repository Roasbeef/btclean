import BtcLean.Impl.ISA.RV64.ExecuteVerifierMaker
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigBase

/-!
  # The linked RV64 legacy verifier prologue

  Checked claims:
  * The 288-byte frame begins with the incoming link. Two argument
    pointer spills lie above the return area.
  * The output initialization uses the same 56 bytes as the two
    earlier loops in opcodeCheckSig.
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

variable {w : Bool} {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- The linked constructor's clear loop has exactly the same body and
tail as the two copies that initialized the objects in opcodeCheckSig. -/
theorem clearCode_verifier (w : Bool) :
    clearCode = ISA.region (maker w) 72 56 := by
  cases w
  · exact (isa_region btcdRV64NewBaseSigVerifier 72 56).property
  exact (isa_region btcdRV64NewBaseSegwitSigVerifier 72 56).property

/-- The stack link and the two live pointer arguments are saved at
their observed offsets before the constructor initializes its output. -/
def verifierSpills (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 0) (r 1)) (sp + 584) (r 10))
    (sp + 608) (r 13)

/-- With guard space, the constructor spills both pointers, reserves
288 bytes and starts clearing the caller's output above the link. -/
theorem verifierEnter (mapped :
    Mapped (makerBase w) (maker w) m)
    (ex : TextAccess p (makerBase w) (maker w).size)
    (safe : DisjointRead sp 616 (makerBase w) (maker w).size)
    (write : Span p.writable sp 616) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 288) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) :
    CheckedArrives p ⟨makerBase w, r, m⟩ (fun t =>
      t.pc = makerBase w + 72 ∧ t.regs 2 = sp ∧
      t.regs 5 = sp + 296 ∧ t.regs 6 = sp + 296 + word 256 ∧ t.regs 27 = r 27 ∧
      t.regs 1 = r 1 ∧ t.regs 16 = r 16 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.regs 12 = r 12 ∧ SecondSliceRegs r t.regs ∧ t.mem = verifierSpills m sp r) := by
  cases w <;> dsimp only [makerBase, maker] at *
  all_goals
    rv_block mapped
    simp only [stack, BitVec.add_assoc, BitVec.reduceAdd]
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
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    have first := saved.afterStore 8 (r 10) (safe.storeField 584 8 (by decide))
    rv_block first
    simp only [BitVec.reduceAdd, store64]
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    have second := first.afterStore 8 (r 13) (safe.storeField 608 8 (by decide))
    rv_block second 72
    simp only [BitVec.reduceAdd]
    exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl⟩, rfl⟩

/-- The constructor's initial writes are confined to its link and the
two slots above the output area, all within the bounded spill span. -/
theorem verifierSpills_framed : Framed m (verifierSpills m sp r) sp 616 := by
  unfold verifierSpills
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.RV64.Execute
