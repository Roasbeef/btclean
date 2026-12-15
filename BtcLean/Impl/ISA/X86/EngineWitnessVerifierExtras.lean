import BtcLean.Impl.ISA.X86.EngineWitnessVerifierLayout

/-!
  # The linked x86-64 error classifier and its argument types

  Checked claims:
  * The three extra ranges share the transaction and script memory.
  * The existing size word and the remaining fields form a single mapped descriptor.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (high interval)

/-- The three additional components belong to the same memory as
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
    exact Or.inr (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_append.mpr (.inl mem))))))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

variable {pk : List UInt8}

/-- The original size word and the additional sixteen bytes map
the actual 24-byte type header without overlapping segments. -/
theorem scriptDescriptor (ok : Segment.Installed m (DigestLayout.parts i count sig pk))
    (extra : Segment.Installed m verifierExtras) :
    Mapped btcdAMD64ScriptErrorTypeBase btcdAMD64ScriptErrorType m := by
  have first : Segment.field btcdAMD64ScriptErrorTypeBase 24 ∈ DigestLayout.parts i count sig pk :=
    List.mem_iff_getElem?.mpr ⟨48, rfl⟩
  have tail : Mapped (btcdAMD64ScriptErrorTypeBase + 8)
      (btcdAMD64ScriptErrorType.extract 8 24) m := extra.mapped (i := 2) rfl
  intro j hj
  change j < 24 at hj
  by_cases small : j < 8
  · exact (ok.installed first j small).trans (by interval_cases j <;> rfl)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
  have fit : k < 16 := by omega
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact (tail k fit).trans (by interval_cases k <;> rfl)

/-- The linked errors.As body is executable in the selected caller's image. -/
theorem errorsAsCode (extra : Segment.Installed m verifierExtras) :
    Loaded live old m btcdAMD64ErrorsAsBase btcdAMD64ErrorsAs
      (UserSpan permissions.executable btcdAMD64ErrorsAsBase btcdAMD64ErrorsAs.size) := by
  refine ⟨extra.mapped (i := 0) rfl, interval (by decide +kernel) ?_,
    high (by decide) (by decide +kernel), separate (by decide) (by decide +kernel)
      (.inl (by decide))⟩
  intro x start last
  refine ⟨?_, le_trans (by decide) start, last.trans_le (by decide +kernel)⟩
  exact lt_of_lt_of_le last (by decide +kernel)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
