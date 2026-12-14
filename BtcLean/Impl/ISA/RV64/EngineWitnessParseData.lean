import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierLayout

/-!
  # The linked RV64 parser error

  Checked claims:
  * The two-word parse error, its interface table, the string header
    and the complete referenced text are present at their pinned
    addresses and retained across writes to private service memory.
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

/-- The fixed parser-error data is installed in the same memory as the scripts. -/
theorem verifierDataInstalled (valid : i < body.inputs.val.length)
    (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) (input : TxIn) :
    Segment.Installed (verifierMemory body i input sig h) verifierData := by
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
    exact Or.inr (List.mem_append.mpr (.inr mem))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- The linked error has the expected errorString table, data pointer
and string header, and its entire referenced message is present. -/
def ParseIssue (heap : Memory) : Prop :=
  readLE heap btcdRV64ErrECDSAParseBase 8 = btcdRV64ErrorStringITabBase ∧
  readLE heap (btcdRV64ErrECDSAParseBase + 8) 8 = btcdRV64ECDSAParseErrorBase ∧
  Mapped btcdRV64ErrorStringITabBase btcdRV64ErrorStringITab heap ∧
  readLE heap btcdRV64ECDSAParseErrorBase 8 = btcdRV64ECDSAParseTextBase ∧
  readLE heap (btcdRV64ECDSAParseErrorBase + 8) 8 = 44 ∧
  Mapped btcdRV64ECDSAParseTextBase
    ("ecdsa public key or signature does not parse".toUTF8.data.map UInt8.toBitVec) heap

/-- Every byte referenced by the error remains the original file-backed
byte after the checked client and the modeled service calls. -/
theorem parseIssue (loaded : Segment.Installed m verifierData)
    (kept : Core.Heap.Preserved live old 296 m heap) : ParseIssue heap := by
  have keep {a : Word} {bytes : Array (BitVec 8)}
      (j : Nat) (idx : verifierData[j]? = some (.image a bytes)) : Mapped a bytes heap := by
    have all : verifierData.all (fun seg => decide
        (old.toNat + 296 ≤ seg.start.toNat ∧ seg.start.toNat + seg.size ≤ 0x4000000)) = true :=
      by decide +kernel
    have fit : old.toNat + 296 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x4000000 :=
      of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_iff_getElem?.mpr ⟨j, idx⟩))
    exact kept.mapped (high (by omega) fit.2)
      (separate (by decide) (by omega) (.inl fit.1)) (loaded.mapped idx)
  have header := keep (a := btcdRV64ErrECDSAParseBase) (bytes := btcdRV64ErrECDSAParse) 2 rfl
  have object := keep (a := btcdRV64ECDSAParseErrorBase) (bytes := btcdRV64ECDSAParseError) 3 rfl
  have h := Btcd.RiscV.Text.readText (by decide +kernel) header
  have o := Btcd.RiscV.Text.readText (by decide +kernel) object
  refine ⟨(h 0 8 (by decide +kernel)).trans (by decide +kernel),
    (h 8 8 (by decide +kernel)).trans (by decide +kernel), ?_,
    (o 0 8 (by decide +kernel)).trans (by decide +kernel),
    (o 8 8 (by decide +kernel)).trans (by decide +kernel), ?_⟩
  · exact keep 1 rfl
  have text : "ecdsa public key or signature does not parse".toUTF8.data.map UInt8.toBitVec =
      btcdRV64ECDSAParseText := by decide +kernel
  rw [text]
  exact keep 0 rfl

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
