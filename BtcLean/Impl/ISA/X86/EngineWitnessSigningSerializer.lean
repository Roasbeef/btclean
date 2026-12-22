import BtcLean.Impl.ISA.X86.EngineWitnessSigningImages

/-!
  # The serialization group in the signing fixture

  Checked claims:
  * All eleven methods are mapped and executable. The first is
    the driver and the last is the caller's captured callback.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment high)

variable {hash sig h : List UInt8} {signature key : Script.Token}

/-- The verifier mapping contains the linked serializer images. -/
theorem serializerInstalledIn {count : Nat} {pk : List UInt8}
    (all : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m serializerImages := by
  apply all.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort, List.mem_append]
    exact Or.inr (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
        (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl mem))))))))))))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- The serialization entry, callback and wire writers are installed
alongside all earlier verifier inputs. -/
theorem serializerInstalled (valid : i < body.inputs.val.length)
    (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) (input : TxIn) :
    Segment.Installed (verifierMemory body i input sig h) serializerImages := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have all : Segment.Installed (verifierMemory body i input sig h)
      (SplitFixture.parts i body.inputs.val.length sig (Script.payToPubKeyHashScript h)
        verifierSegments) :=
    .overlay (SplitFixture.ordered valid fit small bound verifierFits)
  exact serializerInstalledIn all

/-- Every linked method in the serialization group remains mapped
and executable after insertion into the complete caller layout. -/
def SigningSerial (m : Memory) : Prop :=
  ∀ {base : Word} {data : Array (BitVec 8)} (j : Nat),
    serializerImages[j]? = some (.image base data) →
    Loaded live old m base data (UserSpan permissions.executable base data.size)

/-- Each additional linked method is mapped, executable and protected from caller writes. -/
theorem serializerCode {a : Word} {bytes : Array (BitVec 8)}
    (ok : Segment.Installed m serializerImages)
    (j : Nat) (idx : serializerImages[j]? = some (.image a bytes)) :
    Loaded live old m a bytes (UserSpan permissions.executable a bytes.size) := by
  have all : serializerImages.all (fun s => decide (0x400000 ≤ s.start.toNat ∧
      s.start.toNat + s.size ≤ 0x800000)) = true := by
    decide +kernel
  have fit : 0x400000 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x800000 :=
    of_decide_eq_true (List.all_eq_true.mp all _ (List.mem_iff_getElem?.mpr ⟨j, idx⟩))
  have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) fit.1
  refine ⟨ok.mapped idx, interval (by omega) ?_, high (by omega) (by omega),
    separate (by decide) (by omega) (.inl after)⟩
  intro x start last
  exact ⟨by omega, fit.1.trans start, last.trans_le fit.2⟩

/-- The disjoint original image supplies the whole serialization group. -/
theorem signingSerial (installed : Segment.Installed m serializerImages) : SigningSerial m :=
  fun j idx => serializerCode installed j idx

/-- Stores outside the original live code preserve every new method. -/
theorem SigningSerial.after (linked : SigningSerial m)
    (keep : Core.Heap.Preserved live old 296 m heap) : SigningSerial heap :=
  fun j idx => (linked j idx).after keep

/-- The first entry is the double-hash driver. -/
theorem SigningSerial.driver (linked : SigningSerial m) :
    Loaded live old m btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw
      (UserSpan permissions.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size) :=
  linked 0 rfl

/-- The final entry is the caller's captured serialization callback. -/
theorem SigningSerial.callback (linked : SigningSerial m) :
    Loaded live old m btcdAMD64CalcSignatureHashFuncBase btcdAMD64CalcSignatureHashFunc
      (UserSpan permissions.executable btcdAMD64CalcSignatureHashFuncBase
        btcdAMD64CalcSignatureHashFunc.size) :=
  linked 10 rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
