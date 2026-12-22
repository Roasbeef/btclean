import BtcLean.Impl.ISA.RV64.EngineWitnessLegacySite
import BtcLean.Impl.ISA.SingleInfo

/-!
  # The RV64 signing helper's additional mapped segments

  Checked claims:
  * The two normal-path helpers are executable and the SINGLE
    descriptor is readable in the same transaction as the verifier.
  * Protected reads preserve all three ranges.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {m heap : Memory}

/-- All three additional signing ranges of the pinned RV64 executable. -/
structure SigningImages (m : Memory) : Prop where
  /-- The client can strip opcode separators. -/
  strip : Loaded live old m btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw
    (TextAccess permissions btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
  /-- The client can make the transaction copy. -/
  clone : Loaded live old m btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx
    (TextAccess permissions btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
  /-- The allocator receives the array type from the same binary. -/
  single : Loaded live old m btcdRV64SingleTypeBase btcdRV64SingleType
    (Span permissions.readable btcdRV64SingleTypeBase btcdRV64SingleType.size)

/-- Preserving the live bytes keeps the code and data installed. -/
theorem SigningImages.after (code : SigningImages m)
    (keep : Core.Heap.Preserved live old 296 m heap) : SigningImages heap :=
  ⟨code.strip.after keep, code.clone.after keep, code.single.after keep⟩

/-- The installed signing data includes the transaction pointer and record types. -/
theorem signingPlacedIn {count : Nat} {pk : List UInt8}
    (all : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m signingImages := by
  apply all.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_left _ mem)))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- The original clear-flag layout supplies the same signing helper bytes. -/
theorem signingPlaced (valid : i < body.inputs.val.length)
    (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) (input : TxIn)
    (fits : Segment.ordered 0xf000 (verifierSegments ++ [.field 0x1000000 0x4000]) = true) :
    Segment.Installed (verifierMemory body i input sig h) signingImages := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have all : Segment.Installed (verifierMemory body i input sig h)
      (SplitFixture.parts i body.inputs.val.length sig (Script.payToPubKeyHashScript h)
        verifierSegments) :=
    .overlay (SplitFixture.ordered valid fit small bound fits)
  exact signingPlacedIn all

/-- The sorted caller layout supplies the actual signing helper
instructions and its separate read-only 32-byte array descriptor. -/
theorem signingInstalledIn (placed : Segment.Installed m signingImages) :
    SigningImages m := by
  have exec {a : Word} {bytes : Array (BitVec 8)} (k : Nat)
      (idx : signingImages[k]? = some (.image a bytes))
      (fit : a.toNat % 2 = 0 ∧ 0x10000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x400000) :
      Loaded live old m a bytes
        (TextAccess permissions a bytes.size) := by
    have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) fit.2.1
    exact ⟨placed.mapped idx, ⟨fit.1, interval (by omega) (fun _ lo hi =>
      ⟨fit.2.1.trans lo, hi.trans_le fit.2.2⟩)⟩,
      high (by omega) (by omega), separate (by decide) (by omega) (.inl after)⟩
  exact ⟨exec 0 rfl (by decide +kernel), exec 1 rfl (by decide +kernel),
    placed.mapped (i := 4) rfl, readable (by decide), high (by decide) (by decide),
    separate (by decide) (by decide) (by decide)⟩

/-- The clear-flag caller retains its loaded signing code and descriptor. -/
theorem signingInstalled (valid : i < body.inputs.val.length)
    (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) (input : TxIn) :
    SigningImages (verifierMemory body i input sig h) :=
  signingInstalledIn (signingPlaced valid fit unlock size input verifierFits)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
