import BtcLean.Impl.ISA.X86.EngineWitnessVerifierLayout

/-!
  # The linked x86-64 legacy helper images

  Checked claims:
  * The transaction layout installs the signature helpers and memmove.
  * Every byte of each image is protected and executable.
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

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j : State}

open BtcLean.Impl.ISA.RV64.EngineWitness (high)

/-- The seven linked legacy helpers are installed alongside both
selected scripts and the transaction. -/
theorem legacyInstalledIn {count : Nat} {pk : List UInt8}
    (all : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m legacyImages := by
  apply all.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort, List.mem_append]
    exact Or.inr (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl mem))))))))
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

/-- Each additional linked method is mapped, executable and protected from caller writes. -/
theorem legacyCode {a : Word} {bytes : Array (BitVec 8)}
    (ok : Segment.Installed m legacyImages)
    (j : Nat) (idx : legacyImages[j]? = some (.image a bytes)) :
    Loaded live old m a bytes (UserSpan permissions.executable a bytes.size) := by
  have all : legacyImages.all (fun s => decide (0x400000 ≤ s.start.toNat ∧
      s.start.toNat + s.size ≤ 0x800000)) = true := by
    decide +kernel
  have fit : 0x400000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x800000 :=
    of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_iff_getElem?.mpr ⟨j, idx⟩))
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) fit.1
  refine ⟨ok.mapped idx, interval (by omega) ?_, high (by omega) (by omega),
    separate (by decide) (by omega) (.inl after)⟩
  intro x start last
  exact ⟨by omega, fit.1.trans start, last.trans_le fit.2⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
