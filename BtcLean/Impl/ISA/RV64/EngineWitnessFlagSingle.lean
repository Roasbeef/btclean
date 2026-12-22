import BtcLean.Impl.ISA.RV64.EngineWitnessFlagHashCall
import BtcLean.Impl.ISA.RV64.EngineWitnessSingleReturn

/-!
  # The RV64 signing mode test on the selected transaction

  The low mode bits and actual output count select the two paths.
  Only SINGLE with no output for this input allocates the exceptional
  digest and returns directly to the verifier.

  Checked claims:
  * Both branches retain the original constructor fields.
  * Every exceptional allocation reply leads to the independent
    digest bytes and a measured return to the base verifier.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j t u : State} {sig hash : List UInt8} {input : TxIn}

variable {tx : Tx} {v c : State} {offset : Word} {scratch : Memory}

/-- The measured signing prologue preserves all selected engine fields. -/
theorem signingFields (cut : SigningCut u v offset) (view : ConstructorView m u.mem flags i) :
    ConstructorView m v.mem flags i := by
  apply view.after
  intro addr n read
  rw [cut.mem]
  exact signingSaved_frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

/-- At the exceptional return the active engine still names the original
flags, input index and transaction. -/
theorem singleFields (result : SingleReturned u b c) (view : ConstructorView m u.mem flags i) :
    ConstructorView m c.mem flags i := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (result.upper _ _ (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))).trans
      view.argument
  · exact (result.upper _ _ (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))).trans
      view.index
  · intro k hk
    apply Eq.trans _ (view.header k hk)
    apply result.upper
    · interval_cases k <;> decide
    · interval_cases k <;> decide
    interval_cases k <;> exact separate (by decide) (by decide) (by decide)
  · exact (result.upper _ _ (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))).trans
      view.witness
  · exact (result.upper _ _ (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))).trans
      view.taproot

/-- A missing SINGLE output yields the exact exceptional digest at
the measured caller. All other inputs reach the linked script path. -/
def SigningBranch (m : Memory) (flags : Script.Flags) (tx : Tx) (i : Nat)
    (hash : List UInt8) (signature : Script.Token) (method : UInt8) (u : State) : Prop :=
  if Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
    ∃ v a, SigningCut u v 84 ∧ SingleRequest v a ∧
      ∀ scratch, ∃ b c, SingleGrant scratch a b ∧ SingleReturned u b c ∧
        ShaReply.argument c.mem (c.regs 10) (c.regs 11) =
          (Script.Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes ∧
        ConstructorView m c.mem flags i ∧ TxFixture.BodyAt c.mem (window 0 + 8) i tx.body ∧
        Core.Heap.Preserved live old 296 m c.mem
  else
    ∃ v, SigningCut u v 116 ∧ SigningImages v.mem ∧ ConstructorView m v.mem flags i ∧
      TxFixture.BodyAt v.mem (window 0 + 8) i tx.body ∧ Core.Heap.Preserved live old 296 m v.mem

/-- The real mode test compares the selected input index with the
original output count. Every missing-output SINGLE allocation reply
returns the specified digest in the caller's measured slice. -/
theorem signingBranch (caller : ConstructorCaller m tx.body i input sig
    (Script.payToPubKeyHashScript hash) segments)
    (entry : LegacyHashAt m tx.body i hash signature.data method j t u)
    (view : ConstructorView m u.mem flags i) :
    SigningBranch m flags tx i hash signature method u := by
  obtain ⟨v, cut⟩ := entry.branch
  have helpers := entry.helpers.after cut.kept
  have fields := signingFields cut view
  unfold SigningBranch
  split
  next missing =>
    rw [ite_eq_left missing] at cut
    obtain ⟨a, request⟩ := cut.request entry
    refine ⟨v, a, cut, request, ?_⟩
    intro scratch
    obtain ⟨b, answer⟩ := request.grant scratch
    obtain ⟨c, returned⟩ := answer.returned request cut entry
    have seen := singleFields returned view
    have kept := entry.kept.trans returned.kept
    refine ⟨b, c, answer, returned, ?_, seen, caller.embedded seen (transactionKept kept), kept⟩
    rw [Script.Sighash.legacy_single_bug _ _ missing.1 missing.2]
    exact returned.digest
  next regular =>
    rw [ite_eq_right regular] at cut
    have kept := entry.kept.trans cut.kept
    exact ⟨v, cut, helpers, fields, caller.embedded fields (transactionKept kept), kept⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
