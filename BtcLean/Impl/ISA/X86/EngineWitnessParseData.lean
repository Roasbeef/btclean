import BtcLean.Impl.ISA.X86.EngineWitnessVerifierLayout

/-!
  # The pinned x86-64 errECDSAParse object

  Checked claims:
  * The file-backed interface, table, string header and literal are
    all mapped together with the actual transaction.
  * Preserving live reads identifies the two words loaded on either
    failed parse and the exact 44 bytes reached from their data pointer.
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


open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (high)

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
  readLE heap btcdAMD64ErrECDSAParseBase 8 = btcdAMD64ErrorStringITabBase ∧
  readLE heap (btcdAMD64ErrECDSAParseBase + 8) 8 = btcdAMD64ECDSAParseErrorBase ∧
  Mapped btcdAMD64ErrorStringITabBase btcdAMD64ErrorStringITab heap ∧
  readLE heap btcdAMD64ECDSAParseErrorBase 8 = btcdAMD64ECDSAParseTextBase ∧
  readLE heap (btcdAMD64ECDSAParseErrorBase + 8) 8 = 44 ∧
  Mapped btcdAMD64ECDSAParseTextBase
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
  have header := keep (a := btcdAMD64ErrECDSAParseBase) (bytes := btcdAMD64ErrECDSAParse) 2 rfl
  have object := keep (a := btcdAMD64ECDSAParseErrorBase) (bytes := btcdAMD64ECDSAParseError) 3 rfl
  have h := Btcd.RiscV.Text.readText (by decide +kernel) header
  have o := Btcd.RiscV.Text.readText (by decide +kernel) object
  refine ⟨(h 0 8 (by decide +kernel)).trans (by decide +kernel),
    (h 8 8 (by decide +kernel)).trans (by decide +kernel), ?_,
    (o 0 8 (by decide +kernel)).trans (by decide +kernel),
    (o 8 8 (by decide +kernel)).trans (by decide +kernel), ?_⟩
  · exact keep 1 rfl
  have text : "ecdsa public key or signature does not parse".toUTF8.data.map UInt8.toBitVec =
      btcdAMD64ECDSAParseText := by decide +kernel
  rw [text]
  exact keep 0 rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
