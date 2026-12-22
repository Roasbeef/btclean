import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierLayout

/-!
  # The mapped RV64 legacy helpers

  Checked claims:
  * Every legacy helper belongs to the same selected caller.
  * Each helper's bytes are executable and protected from stack writes.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

/-- The sorted caller layout contains all legacy verification callees,
including the separate script and encoding helpers. -/
theorem legacyInstalledIn {count : Nat} {pk : List UInt8}
    (all : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m legacyImages := by
  apply all.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ mem))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- The selected clear-flag fixture contains every linked legacy helper. -/
theorem legacyInstalled (valid : i < body.inputs.val.length)
    (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) (input : TxIn) :
    Segment.Installed (verifierMemory body i input sig h) legacyImages := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have all : Segment.Installed (verifierMemory body i input sig h)
      (SplitFixture.parts i body.inputs.val.length sig (Script.payToPubKeyHashScript h)
        verifierSegments) :=
    .overlay (SplitFixture.ordered valid fit small bound verifierFits)
  exact legacyInstalledIn all

/-- Each legacy method is mapped, executable and protected from caller writes. -/
theorem legacyCode {a : Word} {bytes : Array (BitVec 8)}
    (ok : Segment.Installed m legacyImages)
    (j : Nat) (idx : legacyImages[j]? = some (.image a bytes)) :
    Loaded live old m a bytes (TextAccess permissions a bytes.size) := by
  have all : legacyImages.all (fun s => decide (s.start.toNat % 2 = 0 ∧
      0x10000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x400000)) = true := by
    decide +kernel
  have fit : a.toNat % 2 = 0 ∧ 0x10000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x400000 :=
    of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_iff_getElem?.mpr ⟨j, idx⟩))
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) fit.2.1
  refine ⟨ok.mapped idx, ⟨fit.1, interval (by omega) ?_⟩,
    high (by omega) (by omega), separate (by decide) (by omega) (.inl after)⟩
  intro x lo hi
  exact ⟨fit.2.1.trans lo, hi.trans_le fit.2.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
