import BtcLean.Impl.ISA.X86.VerifyUnlockStrictReply

/-!
  # The extra compact call on a fitting scalar overflow

  If the digits fit their slots but exceed the scalar bound, the
  parser first submits the actual pair and then resets the object.
  Wider values skip this call, as do pairs that need no reset.

  Checked claims:
  * A service path with a continuation supplies a measured reply
    before that continuation in exactly the fitting overflow case.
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

/-- A fitting pair with a scalar outside the group makes one
unsuccessful compact request before the final request. -/
def strictTrial (left right : List UInt8) : Bool :=
  decide ((left.length ≤ 32 ∧ right.length ≤ 32) ∧
    ¬(natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder))

/-- This is the actual failed return, including the cleared output
object and zero in the low half of the return register. -/
def FailedTrial (sig : Nat → Nat → Vector UInt8 64) (s u : State) : Prop :=
  PairReply sig s u ∧ (u.regs 0).truncate 32 = 0 ∧
    ShaReply.argument u.mem (verifySP + 64) 64 = zero

/-- The next request begins at the failed reply or at the same
checked decision point if the extra call is absent. -/
def Tried (sig : Nat → Nat → Vector UInt8 64) (left right : List UInt8)
    (b e t u : State) : Prop :=
  if strictTrial left right then
    ∃ s, StrictRequest false (compactField left ++ compactField right) b e t s ∧
      FailedTrial sig s u
  else u = t

/-- All replies to the extra request, when made, give the same
failed outcome and permit the next checked step. -/
def StrictPlan (sig : Nat → Nat → Vector UInt8 64) (left right : List UInt8)
    (b e t : State) (next : State → Prop) : Prop :=
  if strictTrial left right then
    ∃ s, StrictRequest false (compactField left ++ compactField right) b e t s ∧
      (∃ u, PairReply sig s u) ∧ ∀ u, PairReply sig s u → FailedTrial sig s u ∧ next u
  else next t

/-- Choosing an actual admitted reply yields a trace to the state
from which the continuation runs, including the direct case. -/
theorem StrictPlan.witness {next : State → Prop}
    (h : StrictPlan sig left right b e t next) :
    ∃ u, Tried sig left right b e t u ∧ next u := by
  unfold StrictPlan at h
  unfold Tried
  split at h
  · rename_i yes
    obtain ⟨s, req, ⟨u, reply⟩, finish⟩ := h
    obtain ⟨failed, step⟩ := finish u reply
    exact ⟨u, by rw [ite_eq_left yes]; exact ⟨s, req, failed⟩, step⟩
  · rename_i no
    exact ⟨t, by rw [ite_eq_right no], h⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
