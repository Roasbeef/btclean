import BtcLean.Impl.ISA.Core.CallerMemory
import BtcLean.Impl.ISA.CoreCompactImages
import BtcLean.Impl.ISA.CoreWriterImages
import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.CoreHashImages
import BtcLean.Impl.ISA.CoreStackImages
import BtcLean.Impl.ISA.Core.SequenceScript
import BtcLean.Impl.ISA.X86.VerifySequencePoolSupply

/-!
  # A concrete x86-64 caller for external scripts

  Use the external form of Core's prevector even for short locking
  scripts. Its biased size, data pointer and contents are installed
  before the linked symbols. RDX is non-null but the disabled witness
  flag means no witness bytes are consumed. The setup initializes
  the memory imports and the allocator counter as well. At zero
  image bias, the checker at 0x4800 has a vptr and two method
  slots initialized from the linked relative relocations. The
  static secp256k1 context includes both relocated callback words.

  Checked claims:
  * All segments, including the allocator's private word, are disjoint.
  * Zero in unlisted bytes gives the original caller memory.
  * The caller's two script fields and full locking range read back.
  * The initial count is zero and the memory imports are resolved.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (UserPermit)
open Core.StackItems (Items withItems withRegion)
open Core.SequencePool
open VerifyWitness (sp low resume regs)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable {bytes : List UInt8}

/-- The external data precedes the lowest linked symbol. -/
def data : Word := 0x10000

/-- Keep the original caller with zero policy flags and a non-null
witness argument. The verifier need not inspect its contents. -/
def registers (i : Nat) : Word := if i = 2 then 0x4900 else regs i

/-- The comparison import has its own synthetic resolved address. -/
def comparePC : Word := 0x5400

/-- The C allocator import has a separate synthetic address. -/
def mallocPC : Word := 0x5500

/-- The C deallocator import has a separate synthetic address. -/
def freePC : Word := 0x5600

/-- The fixture gives Core's initialized true vector one byte
outside the mapped ELF and the interpreter's heap. -/
def truthByte : Word := 0x1000000

private def images : List Segment :=
  [.image coreAMD64FreePLTBase coreAMD64FreePLT,
   .image coreAMD64MemmovePLTBase coreAMD64MemmovePLT,
   .image coreAMD64MallocPLTBase coreAMD64MallocPLT,
   .image coreAMD64WriteCompactSizeBase coreAMD64WriteCompactSize,
   .image coreAMD64PrevectorChangeBase coreAMD64PrevectorChange,
   .image coreAMD64PrevectorInsertBase coreAMD64PrevectorInsert,
   .image coreAMD64BuildSignatureScriptBase coreAMD64BuildSignatureScript] ++
    (VerifyWitness.parts.drop 7).take 1 ++
    [.image coreAMD64ParseDerLaxBase coreAMD64ParseDerLax,
     .image coreAMD64PubKeyVerifyBase coreAMD64PubKeyVerify,
     .image coreAMD64IsValidSignatureEncodingBase coreAMD64IsValidSignatureEncoding,
     .image coreAMD64CheckPubKeyEncodingBase coreAMD64CheckPubKeyEncoding] ++
    (VerifyWitness.parts.drop 8).take 1 ++
    [.image coreAMD64PopStackBase coreAMD64PopStack,
     .image coreAMD64FindAndDeleteBase coreAMD64FindAndDelete,
     .image coreAMD64CheckSignatureEncodingBase coreAMD64CheckSignatureEncoding,
     .image coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig] ++
    (VerifyWitness.parts.drop 9).take 3 ++
    [.image coreAMD64OutputWriterBase coreAMD64OutputWriter,
     .image coreAMD64VerifyECDSASignatureBase coreAMD64VerifyECDSASignature,
     .image coreAMD64SignatureHashBase coreAMD64SignatureHash,
     .image coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature] ++
    (VerifyWitness.parts.drop 12).take 3 ++
    [.image coreAMD64Ripemd160CtorBase coreAMD64Ripemd160Ctor,
     .image coreAMD64Ripemd160WriteBase coreAMD64Ripemd160Write,
     .image coreAMD64Ripemd160FinalizeBase coreAMD64Ripemd160Finalize,
     .image coreAMD64Sha256CtorBase coreAMD64Sha256Ctor,
     .image coreAMD64Sha256WriteBase coreAMD64Sha256Write,
     .image coreAMD64Sha256FinalizeBase coreAMD64Sha256Finalize,
     .image coreAMD64Sha256ResetBase coreAMD64Sha256Reset,
     .image coreAMD64SecpPubKeyParseBase coreAMD64SecpPubKeyParse,
     .image coreAMD64SecpParseCompactBase coreAMD64SecpParseCompact,
     .image coreAMD64SecpSignatureNormalizeBase coreAMD64SecpSignatureNormalize,
     .image coreAMD64SecpVerifyBase coreAMD64SecpVerify] ++
    (VerifyWitness.parts.drop 15).take 3 ++
    [.image coreAMD64LegacyOneBase coreAMD64LegacyOne,
     .image coreAMD64Ripemd160IVBase coreAMD64Ripemd160IV,
     .image coreAMD64Sha256IVBase coreAMD64Sha256IV] ++
    (VerifyWitness.parts.drop 18).take 1 ++
    [.image coreAMD64SecpContextBase coreAMD64SecpContextLoaded,
     .field coreAMD64TransactionCheckerSlot coreAMD64TransactionCheckerRelocations[1],
     .field (coreAMD64TransactionCheckerSlot + 48) coreAMD64TransactionCheckerRelocations[7],
     .field coreAMD64MemcmpSlot comparePC, .field coreAMD64FreeSlot freePC,
     .field coreAMD64MemmoveSlot move, .field coreAMD64MallocSlot mallocPC,
     .field coreAMD64SecpContextSlotBase coreAMD64SecpContextTarget] ++
    (VerifyWitness.parts.drop 19).take 2 ++
    [.field coreAMD64TrueVector truthByte, .field (coreAMD64TrueVector + 8) (truthByte + 1),
     .field (coreAMD64TrueVector + 16) (truthByte + 1), .field coreAMD64FalseGuard 1,
     .field coreAMD64FalseVector 0, .field (coreAMD64FalseVector + 8) 0,
     .field (coreAMD64FalseVector + 16) 0] ++
    VerifyWitness.parts.drop 22 ++ [.image truthByte #[1], .field tag 0]

/-- The original stack, canary and status are loaded along with the
two script objects, external data, code, loader and private counter. -/
def parts (bytes : List UInt8) : List Segment :=
  [.field 0x201c 0, .field 0x3000 data, .field 0x3008 (word bytes.length),
   .field 0x301c (word (bytes.length + 29))] ++
    ([.field 0x4000 0xffffffff, .field 0x4800 coreAMD64TransactionCheckerSlot] ++
      (VerifyWitness.parts.drop 4).take 1 ++
      [.image data (bytes.map UInt8.toBitVec).toArray] ++
      (VerifyWitness.parts.drop 5).take 2 ++
      [.image coreAMD64MemcmpPLTBase coreAMD64MemcmpPLT] ++ images)

/-- A static address selects a segment index. Each use checks the
complete segment at that position in the actual script layout. -/
def imageIndex (a : Word) : Nat :=
  (parts []).findIdx fun seg => seg.start == a

/-- The represented script and original pinned images take priority over the caller. -/
def memory [supplied : Core.CallerMemory (BitVec 64)] (bytes : List UInt8) : Memory :=
  Segment.loadWith supplied.bytes (parts bytes)

/-- With the default caller, the fixed segment table determines every byte. -/
theorem memory_zero (bytes : List UInt8) : memory bytes = Segment.load (parts bytes) :=
  Segment.loadWith_zero _

private theorem orderedImages :
    Segment.ordered (coreAMD64MemcmpPLTBase.toNat + coreAMD64MemcmpPLT.size) images = true := by
  decide +kernel

/-- Every permitted locking script ends below the stub. All caller,
code and private segments fit without overlap or wrap. -/
theorem ordered (small : bytes.length ≤ 10000) : Segment.ordered 0 (parts bytes) = true := by
  change Segment.ordered 0
    (.field 0x201c 0 :: .field 0x3000 data :: .field 0x3008 (word bytes.length) ::
     .field 0x301c (word (bytes.length + 29)) :: .field 0x4000 0xffffffff ::
     .field 0x4800 coreAMD64TransactionCheckerSlot ::
     .field 0x6028 0xc0ffee :: .image data (bytes.map UInt8.toBitVec).toArray ::
     ⟨0x27000, 4096, fun _ => 0x5a⟩ :: .field 0x28008 0x5000 ::
     .image coreAMD64MemcmpPLTBase coreAMD64MemcmpPLT :: images) = true
  simp only [Segment.ordered, Segment.field, Segment.image, List.size_toArray, List.length_map,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by decide, by decide, rfl, rfl,
    rfl, by decide, by decide, ⟨by decide, ?_⟩, ⟨?_, by decide⟩, by decide,
    ⟨by decide, by decide +kernel⟩, orderedImages⟩
  · change 0x10000 + bytes.length ≤ 2 ^ 64
    omega
  change 0x10000 + bytes.length ≤ 0x27000
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The empty scriptSig and external scriptPubKey have the selected
lengths and exact locking bytes. -/
theorem scripts (small : bytes.length ≤ 10000) :
    readLE (memory bytes) (registers 7 + 28) 4 = 0 ∧
    Core.Storage (memory bytes) (registers 6) data bytes.length ∧
    Core.ScriptRange (memory bytes) data (data + word bytes.length) bytes := by
  have ok := ordered small
  exact ⟨Core.SequenceScript.readSizeWith (i := 0) (n := 0) ok rfl (by decide),
    .inr ⟨Core.SequenceScript.readSizeWith (i := 3) ok rfl (by omega),
      Segment.readFieldWith (i := 1) ok rfl⟩,
    Core.SequenceScript.scriptWith (i := 7) ok rfl small (by decide)⟩

/-- The canary and original caller return word match the replay frame. -/
theorem caller (small : bytes.length ≤ 10000) :
    readLE (memory bytes) (0x6000 + 40) 8 = 0xc0ffee ∧
      readLE (memory bytes) (sp + 2632) 8 = 0x5000 :=
  ⟨Segment.readFieldWith (i := 6) (ordered small) rfl,
    Segment.readFieldWith (i := 9) (ordered small) rfl⟩

/-- The first call starts with zero issued payloads, a mapped stub
and a readable, resolved jump slot. -/
theorem supply (small : bytes.length ≤ 10000) : Supply (memory bytes) 0 := by
  have ok := ordered small
  have init : readLE (memory bytes) tag 8 = 0 := Segment.readFieldWith (i := imageIndex tag) ok rfl
  refine ⟨?_, Segment.mappedWith (i := imageIndex coreAMD64MemmovePLTBase) ok rfl,
    executable (by decide) (by decide +kernel), readable (by decide),
    Segment.readFieldWith (i := imageIndex coreAMD64MemmoveSlot) ok rfl, by decide⟩
  exact congrArg BitVec.toNat init

/-- The linked memcmp stub and resolved jump slot come from the
same ordered segments as the two script objects. -/
theorem comparison (small : bytes.length ≤ 10000) :
    Mapped coreAMD64MemcmpPLTBase coreAMD64MemcmpPLT (memory bytes) ∧
    readLE (memory bytes) coreAMD64MemcmpSlot 8 = comparePC :=
  ⟨Segment.mappedWith (i := imageIndex coreAMD64MemcmpPLTBase) (ordered small) rfl,
    Segment.readFieldWith (i := imageIndex coreAMD64MemcmpSlot) (ordered small) rfl⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool
