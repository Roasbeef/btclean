import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierLayout

/-!
  # The RV64 CHECKSIG classification ranges

  Checked claims:
  * The new type bytes and both linked methods fit the selected transaction layout.
  * The descriptor combines the existing pinned size and its remaining type fields.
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

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- The four additional components belong to the same memory as
the selected input and the two scripts. -/
theorem verifierExtrasInstalled (valid : i < body.inputs.val.length)
    (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) (input : TxIn) :
    Segment.Installed (verifierMemory body i input sig h) verifierExtras := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have all : Segment.Installed (verifierMemory body i input sig h)
      (SplitFixture.parts i body.inputs.val.length sig (Script.payToPubKeyHashScript h)
        verifierSegments) :=
    .overlay (SplitFixture.ordered valid fit small bound verifierFits)
  apply all.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort, List.mem_append]
    exact Or.inl (List.mem_append.mpr (.inr mem))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

variable {count : Nat} {pk : List UInt8}

/-- The original size word and the additional sixteen bytes map
the actual 24-byte type header without overlapping segments. -/
theorem scriptDescriptor (ok : Segment.Installed m (DigestLayout.parts i count sig pk))
    (extra : Segment.Installed m verifierExtras) :
    Mapped btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType m := by
  have first : Segment.field btcdRV64ScriptErrorTypeBase 24 ∈ DigestLayout.parts i count sig pk :=
    List.mem_iff_getElem?.mpr ⟨50, rfl⟩
  have tail : Mapped (btcdRV64ScriptErrorTypeBase + 8)
      (btcdRV64ScriptErrorType.extract 8 24) m := extra.mapped (i := 3) rfl
  intro j hj
  change j < 24 at hj
  by_cases small : j < 8
  · exact (ok.installed first j small).trans (by interval_cases j <;> rfl)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
  have fit : k < 16 := by omega
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact (tail k fit).trans (by interval_cases k <;> rfl)

/-- The caller obtains both executable error classification ranges,
with the same text and protection requirements as the other helpers. -/
theorem extraCode {a : Word} {bytes : Array (BitVec 8)}
    (extra : Segment.Installed m verifierExtras)
    (j : Nat) (idx : verifierExtras[j]? = some (.image a bytes))
    (fit : a.toNat % 2 = 0 ∧ 0x10000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x400000) :
    Loaded live old m a bytes (TextAccess permissions a bytes.size) := by
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) fit.2.1
  refine ⟨extra.mapped idx, ⟨fit.1, interval (by omega) ?_⟩,
    high (by omega) (by omega), separate (by decide) (by omega) (.inl after)⟩
  intro x lo hi
  exact ⟨fit.2.1.trans lo, hi.trans_le fit.2.2⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
