import BtcLean.Impl.ISA.X86.EngineWitnessPatternFrame

/-!
  # The exact linked byte allocator and element type

  Checked claims:
  * The original executable allocator and readable byte descriptor
    survive all preceding parser, verifier and removal calls.
  * The original SHA-256 code stays loaded along the same call path.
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

variable {x j l k : State}

/-- The three encoding calls share the executable allocator image and
the byte type. Its size, alignment and pointer count match a byte slice. -/
structure PatternCode (m : Memory) : Prop where
  /-- The image at the allocator address is executable. -/
  allocator : Loaded live old m btcdAMD64MakeSliceBase btcdAMD64MakeSlice
    (UserSpan permissions.executable btcdAMD64MakeSliceBase btcdAMD64MakeSlice.size)
  /-- The mounted byte descriptor is readable. -/
  element : Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
    (UserSpan permissions.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size)
  /-- The descriptor has the actual type fields of uint8. -/
  info : DigestInfo m btcdAMD64DigestTypeBase btcdAMD64ByteTypeBase
  /-- The remaining helper bytes stay installed. -/
  code : ∀ {addr : Word} {bytes : Array (BitVec 8)} (index : Nat),
    legacyImages[index]? = some (.image addr bytes) →
    Loaded live old m addr bytes (UserSpan permissions.executable addr bytes.size)
  /-- The one-shot SHA-256 entry is the same image used by the earlier key hash. -/
  sha256 : Loaded live old m btcdAMD64Sha256Base btcdAMD64Sha256
    (UserSpan permissions.executable btcdAMD64Sha256Base btcdAMD64Sha256.size)

/-- The two actual nested calls preserve the allocation method, byte
descriptor and remaining helper code from the original image. -/
theorem PatternAllocation.code (request : PatternAllocation signature l k)
    (start : PatternEntry j l) (invoke : RemovalEntry r x j)
    (base : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (kept : Core.Heap.Preserved live old 296 m j.mem) : PatternCode k.mem := by
  have hold : Core.Heap.Preserved live old 296 j.mem k.mem :=
    fun _ _ held gap => request.both start _ _ (outside (by decide) (by decide) held gap)
  have all := kept.trans hold
  obtain ⟨typ, elem⟩ := DigestLayout.typesIn base
  have alloc : Loaded live old m btcdAMD64MakeSliceBase btcdAMD64MakeSlice
      (UserSpan permissions.executable btcdAMD64MakeSliceBase btcdAMD64MakeSlice.size) :=
    DigestLayout.codeIn base 15 rfl (by decide +kernel)
  exact ⟨alloc.after all, elem.after all, DigestInfo.amd64 (typ.after all).1 (elem.after all).1,
    (fun idx loc => (invoke.code idx loc).after hold), (DigestLayout.hashesIn base).2.after all⟩

/-- The two verifier frames preserve all live static resources below
and above the protected stack interval. -/
theorem RemovalEntry.kept (invoke : RemovalEntry r x j) (step : LegacyMethod r x) :
    Core.Heap.Preserved live old 296 r.mem j.mem :=
  fun _ _ held gap => invoke.frame step _ _ (outside (by decide) (by decide) held gap)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
