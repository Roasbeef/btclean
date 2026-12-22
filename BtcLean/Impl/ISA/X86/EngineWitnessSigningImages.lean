import BtcLean.Impl.ISA.SingleInfo
import BtcLean.Impl.ISA.X86.EngineWitnessLegacyLayout

/-!
  # The x86-64 signing paths share one pinned layout

  Checked claims:
  * The two normal-path callees and newobject are executable.
  * The array descriptor supplies the real size, element pointer and count.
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

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

open BtcLean.Impl.ISA.RV64.EngineWitness (high)

/-- The two signing helpers and the five allocation descriptors
are installed alongside all earlier verifier inputs. -/
theorem signingInstalledIn {pk : List UInt8}
    (all : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m signingImages := by
  apply all.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort, List.mem_append]
    exact Or.inr (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
        (List.mem_append.mpr (.inl mem))))))))))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- The original clear-flag layout installs the same signing helper bytes. -/
theorem signingInstalled (valid : i < body.inputs.val.length)
    (fit : body.inputs.val.length ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) (input : TxIn) :
    Segment.Installed (verifierMemory body i input sig h) signingImages := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have all : Segment.Installed (verifierMemory body i input sig h)
      (SplitFixture.parts i body.inputs.val.length sig (Script.payToPubKeyHashScript h)
        verifierSegments) :=
    .overlay (SplitFixture.ordered valid fit small bound verifierFits)
  exact signingInstalledIn all

/-- Both signing paths have their own linked resources in the same memory. -/
structure SigningImages (m : Memory) : Prop where
  /-- The ordinary path can remove opcode separators. -/
  strip : Loaded live old m btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw
    (UserSpan permissions.executable btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw.size)
  /-- The regular path can make a copy of the transaction. -/
  clone : Loaded live old m btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx
    (UserSpan permissions.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
  /-- The missing-output branch calls the linked allocator. -/
  alloc : Loaded live old m btcdAMD64NewObjectBase btcdAMD64NewObject
    (UserSpan permissions.executable btcdAMD64NewObjectBase btcdAMD64NewObject.size)
  /-- The single-output array descriptor is readable. -/
  array : Loaded live old m btcdAMD64SingleTypeBase btcdAMD64SingleType
    (UserSpan permissions.readable btcdAMD64SingleTypeBase btcdAMD64SingleType.size)
  /-- The byte descriptor is readable. -/
  byte : Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
    (UserSpan permissions.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size)

/-- Preserving the live data also preserves all five signing resources. -/
theorem SigningImages.after (image : SigningImages m)
    (keep : Core.Heap.Preserved live old 296 m heap) : SigningImages heap :=
  ⟨image.strip.after keep, image.clone.after keep, image.alloc.after keep,
    image.array.after keep, image.byte.after keep⟩

/-- Both descriptors yield the fields of the linked 32-byte array. -/
theorem SigningImages.info (image : SigningImages m) :
    SingleInfo m btcdAMD64SingleTypeBase btcdAMD64ByteTypeBase :=
  SingleInfo.amd64 image.array.1 image.byte.1

/-- Both code ranges are executable, and the 32-byte array and
single byte descriptors come from the same pinned executable. -/
theorem signingCode (base : Segment.Installed m
    (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (extra : Segment.Installed m signingImages) : SigningImages m := by
  have exec {a : Word} {data : Array (BitVec 8)} (k : Nat)
      (idx : signingImages[k]? = some (.image a data))
      (fit : 0x400000 ≤ a.toNat ∧ a.toNat + data.size ≤ 0x800000) :
      Loaded live old m a data (UserSpan permissions.executable a data.size) := by
    have after : old.toNat + 296 ≤ a.toNat := le_trans (by decide) fit.1
    refine ⟨extra.mapped idx, interval (by omega) ?_, high (by omega) (by omega),
      separate (by decide) (by omega) (.inl after)⟩
    intro x start last
    exact ⟨by omega, fit.1.trans start, last.trans_le fit.2⟩
  exact ⟨exec 0 rfl (by decide +kernel), exec 1 rfl (by decide +kernel),
    DigestLayout.codeIn base 13 rfl (by decide +kernel),
    ⟨extra.mapped (i := 4) rfl, readable (by decide +kernel), high (by decide) (by decide),
      separate (by decide) (by decide) (by decide)⟩, (DigestLayout.typesIn base).2⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
