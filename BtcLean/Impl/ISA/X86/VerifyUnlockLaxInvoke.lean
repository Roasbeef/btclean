import BtcLean.Impl.ISA.X86.VerifyUnlockLaxDirect
import BtcLean.Impl.ISA.X86.VerifyUnlockStrictTrial
import BtcLean.Impl.ISA.X86.VerifyUnlockLaxLast
import BtcLean.Impl.ISA.X86.VerifyUnlockStrictReset

/-!
  # All final compact calls for a lax x86-64 signature

  The two width checks precede scalar validation. A scalar outside
  the group can cause an extra failed request only if the original
  contents fit both fixed-size slots.

  Checked claims:
  * Every checked width decision reaches the matching final request
    and DER return for all admissible compact replies.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash signature key left right input output : List UInt8} {m : Memory} {x z code : Nat}
  {y k b e w q s t u c out : State} {deep reset : Bool}
  {sig : Nat → Nat → Vector UInt8 64} {encode : Point → Vector UInt8 64}

/-- A fitting pair uses the direct call. The measured response
determines any later reset. A wide integer jumps straight to reset. -/
theorem LaxChoice.invoke [supplied : Core.CallerMemory (BitVec 64)]
    (h : LaxChoice left right b e q t) (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep) (size : hash.length = 20)
    (pair : LaxFields signature.dropLast left right x z)
    (sig : Nat → Nat → Vector UInt8 64) :
    StrictPlan sig left right b e t (StrictLast sig left right y b e) := by
  unfold StrictPlan strictTrial
  by_cases fit : left.length ≤ 32 ∧ right.length ≤ 32
  · obtain ⟨s, direct⟩ := h.direct entry source size fit.1 fit.2
    by_cases good : natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder
    · rw [ite_eq_right (fun trial => (of_decide_eq_true trial).2 good)]
      apply StrictRequest.laxLast (s := s) _ entry source size pair sig
      rw [strictReset, decide_eq_false (not_not.mpr good), keptDigits, ite_eq_left good,
        keptDigits, ite_eq_left (And.intro good.2 good.1)]
      exact direct
    rw [ite_eq_left (decide_eq_true (And.intro fit good))]
    refine ⟨s, direct, direct.reply sig, ?_⟩
    intro u reply
    obtain ⟨live, pc, top, result, cleared⟩ := direct.failed fit.1 fit.2 good reply
    obtain ⟨_, req⟩ := live.resetRequest entry source size top (.inr ⟨pc, result⟩)
    exact ⟨⟨reply, result, cleared⟩, req.laxLastReset entry source size pair good sig⟩
  rw [ite_eq_right (fun trial => fit (of_decide_eq_true trial).1)]
  have bad : ¬(natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder) := by
    intro good
    have lo := kept_width_of_head pair.left right
    have hi := kept_width_of_head pair.right left
    rw [keptDigits, ite_eq_left good] at lo
    rw [keptDigits, ite_eq_left good.symm] at hi
    exact fit ⟨lo, hi⟩
  obtain ⟨_, req⟩ := h.2.1.resetRequest entry source size h.2.2.1 (.inl (h.wide fit))
  exact req.laxLastReset entry source size pair bad sig

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
