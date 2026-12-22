import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierLayout

/-!
  # Installing the ordinary RV64 serialization group

  Checked claims:
  * The selected layout maps all thirteen methods and trampolines.
  * Their executable bytes survive stores preserving the caller's live data.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {sig h : List UInt8} {signature key : Script.Token}

/-- The verifier mapping contains the linked serializer images. -/
theorem serializerPlacedIn {count : Nat} {pk : List UInt8}
    (all : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m serializerImages := by
  apply all.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ mem))))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- The serializer and both linked trampolines are installed at their
actual addresses in the selected transaction. -/
theorem serializerPlaced (valid : i < body.inputs.val.length)
    (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) (input : TxIn)
    (fits : Segment.ordered 0xf000 (verifierSegments ++ [.field 0x1000000 0x4000]) = true) :
    Segment.Installed (verifierMemory body i input sig h) serializerImages := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have all : Segment.Installed (verifierMemory body i input sig h)
      (SplitFixture.parts i body.inputs.val.length sig (Script.payToPubKeyHashScript h)
        verifierSegments) :=
    .overlay (SplitFixture.ordered valid fit small bound fits)
  exact serializerPlacedIn all

/-- Each additional linked method is mapped, executable and protected from caller writes. -/
theorem serializerCode {a : Word} {bytes : Array (BitVec 8)}
    (ok : Segment.Installed m serializerImages)
    (j : Nat) (idx : serializerImages[j]? = some (.image a bytes)) :
    Loaded live old m a bytes (TextAccess permissions a bytes.size) := by
  have all : serializerImages.all (fun s => decide (s.start.toNat % 2 = 0 ∧
      0x10000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x400000)) = true := by
    decide +kernel
  have fit : a.toNat % 2 = 0 ∧ 0x10000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x400000 :=
    of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_iff_getElem?.mpr ⟨j, idx⟩))
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) fit.2.1
  refine ⟨ok.mapped idx, ⟨fit.1, interval (by omega) ?_⟩,
    high (by omega) (by omega), separate (by decide) (by omega) (.inl after)⟩
  intro x lo hi
  exact ⟨fit.2.1.trans lo, hi.trans_le fit.2.2⟩

/-- All members of the installed group are executable and retained. -/
def SigningSerial (m : Memory) : Prop :=
  ∀ {base : Word} {bytes : Array (BitVec 8)} (k : Nat),
    serializerImages[k]? = some (.image base bytes) →
    Loaded live old m base bytes (TextAccess permissions base bytes.size)

/-- The disjoint layout supplies every serialization image. -/
theorem signingSerial (placed : Segment.Installed m serializerImages) :
    SigningSerial m :=
  fun k idx => serializerCode placed k idx

/-- The same code is executable after any writes protecting its bytes. -/
theorem SigningSerial.after (images : SigningSerial m)
    (kept : Core.Heap.Preserved live old 296 m heap) : SigningSerial heap :=
  fun k idx => (images k idx).after kept

/-- The installed hash driver starts at its linked entry. -/
theorem SigningSerial.driver (images : SigningSerial m) :
    Loaded live old m btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw
      (TextAccess permissions btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size) :=
  images 0 rfl

/-- The installed callback starts at the captured method address. -/
theorem SigningSerial.callback (images : SigningSerial m) :
    Loaded live old m btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc
      (TextAccess permissions btcdRV64CalcSignatureHashFuncBase
        btcdRV64CalcSignatureHashFunc.size) :=
  images 10 rfl

/-- The additional hash trampoline is installed at its linked address. -/
theorem SigningSerial.jump (images : SigningSerial m) :
    Loaded live old m btcdRV64DoubleHashRawTrampolineBase btcdRV64DoubleHashRawTrampoline
      (TextAccess permissions btcdRV64DoubleHashRawTrampolineBase
        btcdRV64DoubleHashRawTrampoline.size) :=
  images 11 rfl

/-- The serializer call passes through its installed trampoline. -/
theorem SigningSerial.encodeJump (images : SigningSerial m) :
    Loaded live old m btcdRV64TxEncodeTrampolineBase btcdRV64TxEncodeTrampoline
      (TextAccess permissions btcdRV64TxEncodeTrampolineBase btcdRV64TxEncodeTrampoline.size) :=
  images 12 rfl

/-- The writer method targets the installed transaction encoder. -/
theorem SigningSerial.encode (images : SigningSerial m) :
    Loaded live old m btcdRV64TxEncodeBase btcdRV64TxEncode
      (TextAccess permissions btcdRV64TxEncodeBase btcdRV64TxEncode.size) :=
  images 4 rfl

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
