import BtcLean.Impl.ISA.Core.CallerMemory
import BtcLean.Impl.ISA.Core.SequenceScript
import BtcLean.Impl.ISA.RV64.VerifySequencePoolService

/-!
  # The RV64 Core verifier with external script storage

  The caller stores the complete locking script at 0x10000 and
  points the prevector at it, even for short scripts. The loader
  binds the memory helpers, the malloc and free slots used by
  prevector and the two virtual calls of the legacy checker.
  The VM cannot write the script,
  linked code, constants or the private allocator index.

  Checked claims:
  * The signature helpers share the same mapped image as the locking interpreter.
  * All segments are disjoint for scripts up to 10,000 bytes.
  * The verifier sees the linked symbols, initialized witness
    guard and the caller's canary under the pool permissions.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequenceFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (interval separate Segment)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (Images permissions respond fills atDelete)
open Tokenizer (word)

set_option maxRecDepth 16384

/-- The caller provides a nonnull witness argument. With the witness
bit clear the verifier never reads its contents on this path. -/
def regs (i : Nat) : Word := if i = 12 then 0x4900 else VerifyPairExample.regs i

/-- The loader installs six resolved library stubs. The initialized
true vector owns the byte 1 at 0x13000 and the false vector is empty.
Their header addresses come from the pinned zero-fill symbols. -/
def images : List Segment :=
  [.image 0x13000 #[1],
   .image coreRV64FreePLTBase coreRV64FreePLT,
   .image coreRV64MemcpyPLTBase coreRV64MemcpyPLT,
   .image coreRV64MemcmpPLTBase coreRV64MemcmpPLT,
   .image coreRV64MemsetPLTBase coreRV64MemsetPLT,
   .image coreRV64MemmovePLTBase coreRV64MemmovePLT,
   .image coreRV64MallocPLTBase coreRV64MallocPLT,
   .image coreRV64WriteCompactSizeBase coreRV64WriteCompactSize,
   .image coreRV64PrevectorChangeBase coreRV64PrevectorChange,
   .image coreRV64PrevectorInsertBase coreRV64PrevectorInsert,
   .image coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript,
   .image coreRV64StackCopyBase coreRV64StackCopy,
   .image coreRV64ParseDerLaxBase coreRV64ParseDerLax,
   .image coreRV64PubKeyVerifyBase coreRV64PubKeyVerify,
   .image coreRV64IsValidSignatureEncodingBase coreRV64IsValidSignatureEncoding,
   .image coreRV64CheckPubKeyEncodingBase coreRV64CheckPubKeyEncoding,
   .image coreRV64StackMoveBase coreRV64StackMove,
   .image coreRV64PopStackBase coreRV64PopStack,
   .image coreRV64FindAndDeleteBase coreRV64FindAndDelete,
   .image coreRV64CheckSignatureEncodingBase coreRV64CheckSignatureEncoding,
   .image coreRV64EvalCheckSigBase coreRV64EvalCheckSig] ++
  (VerifyWitness.parts.drop 10).take 3 ++
  [.image coreRV64OutputWriterBase coreRV64OutputWriter,
   .image coreRV64SignatureHashBase coreRV64SignatureHash,
   .image coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature] ++
  (VerifyWitness.parts.drop 13).take 3 ++
  [.image coreRV64Ripemd160CtorBase coreRV64Ripemd160Ctor,
   .image coreRV64Ripemd160WriteBase coreRV64Ripemd160Write,
   .image coreRV64Ripemd160FinalizeBase coreRV64Ripemd160Finalize,
   .image coreRV64Sha256CtorBase coreRV64Sha256Ctor,
   .image coreRV64Sha256WriteBase coreRV64Sha256Write,
   .image coreRV64Sha256FinalizeBase coreRV64Sha256Finalize,
   .image coreRV64Sha256ResetBase coreRV64Sha256Reset] ++
  [.image coreRV64SecpPubKeyParseBase coreRV64SecpPubKeyParse,
   .image coreRV64SecpParseCompactBase coreRV64SecpParseCompact,
   .image coreRV64SecpSignatureNormalizeBase coreRV64SecpSignatureNormalize,
   .image coreRV64SecpVerifyBase coreRV64SecpVerify] ++
  (VerifyWitness.parts.drop 16).take 3 ++
  [.image coreRV64InverseFiveBase coreRV64InverseFive] ++
  (VerifyWitness.parts.drop 19).take 3 ++
  [.image coreRV64InverseThirteenBase coreRV64InverseThirteen,
   .image coreRV64EvalDispatchBase coreRV64EvalDispatch,
   .image coreRV64LegacyOneBase coreRV64LegacyOne] ++
  [.image coreRV64SecpContextBase coreRV64SecpContextLoaded] ++
  [.field (coreRV64TransactionCheckerVTableBase + 16) coreRV64TransactionCheckerRelocations[1],
   .field (coreRV64TransactionCheckerVTableBase + 64) coreRV64TransactionCheckerRelocations[7],
   .field coreRV64SecpContextSlotBase coreRV64SecpContextTarget,
   .field coreRV64FreeSlot 0x5600, .field coreRV64MemcpySlot 0x5700,
   .field coreRV64MemcmpSlot 0x5200,
   .field coreRV64MemsetSlot fill, .field coreRV64MemmoveSlot 0x5300,
   .field coreRV64MallocSlot 0x5500, .field 0xd04a98 0x6028,
   .field coreRV64LegacyOneSlotBase coreRV64LegacyOneTarget,
   .field coreRV64SecpContextGOTBase coreRV64SecpContextGOTTarget,
   .field coreRV64TrueVector 0x13000, .field (coreRV64TrueVector + 8) 0x13001,
   .field (coreRV64TrueVector + 16) 0x13001,
   .field coreRV64FalseVector 0, .field (coreRV64FalseVector + 8) 0,
   .field (coreRV64FalseVector + 16) 0] ++ VerifyWitness.parts.drop 25

/-- The empty scriptSig, external locking script, caller stack and
linked symbols occupy ordered intervals below the heap. -/
def parts (bytes : List UInt8) : List Segment :=
  [.field 0x201c 0, .field 0x3000 0x10000, .field 0x3008 (word bytes.length),
   .field 0x301c (word (bytes.length + 29)), .field 0x4000 0xffffffff,
   .field 0x4800 (coreRV64TransactionCheckerVTableBase + 16),
   .field 0x6028 0xc0ffee, ⟨0x7000, 4096, fun _ => 0x5a⟩, .field 0x8008 0x5000,
   .image 0x10000 (bytes.map UInt8.toBitVec).toArray] ++ images

/-- Locate a static segment by its linked address. Each use still
checks the complete segment at this index against the actual script. -/
def imageIndex (a : Word) : Nat :=
  (parts []).findIdx fun seg => seg.start == a

/-- The linked segments take priority over the caller's transaction. -/
def memory [supplied : Core.CallerMemory (BitVec 64)] (bytes : List UInt8) : Memory :=
  Segment.loadWith supplied.bytes (parts bytes)

/-- With the default caller every gap in the loaded image contains zero. -/
theorem memory_zero (bytes : List UInt8) : memory bytes = Segment.load (parts bytes) :=
  Segment.loadWith_zero _

/-- The runtime must preserve all caller storage below the heap. -/
def live (a : Word) : Prop := a.toNat < 0x4000000

/-- All protected storage lies below the first possible allocation. -/
theorem bounded : SequencePool.Low live := fun _ h => h

variable {bytes : List UInt8} (small : bytes.length ≤ 10000)

private theorem placed : Segment.ordered 0x13000 images = true := by decide +kernel

include small in
/-- The full locking script fits before the first linked instruction. -/
theorem ordered : Segment.ordered 0 (parts bytes) = true := by
  simp only [parts, List.cons_append, List.nil_append, Segment.ordered, Segment.field,
    Segment.image, List.size_toArray, List.length_map, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ⟨by decide, ?_⟩, ?_⟩
  · rw [show (0x10000 : Word).toNat = 0x10000 by decide]
    omega
  · have step := placed
    change Segment.ordered (0x10000 + bytes.length) (_ :: _) = true
    rw [Segment.ordered, Bool.and_eq_true, decide_eq_true_eq]
    change Segment.ordered 0x13000 (_ :: _) = true at step
    rw [Segment.ordered, Bool.and_eq_true, decide_eq_true_eq] at step
    exact ⟨⟨by omega, step.1.2⟩, step.2⟩

variable {a : Word} {n : Nat} {code : Array (BitVec 8)}

/-- Every byte below the heap survives allocations, including the transaction. -/
theorem keptRegion (fit : a.toNat + n ≤ 0x4000000) : Span live a n :=
  interval (by omega) fun _ _ hi => hi.trans_le fit

/-- The low region preserves the static data through every allocation. -/
theorem kept (fit : a.toNat + n ≤ 0x1000000) : Span live a n :=
  keptRegion (by omega)

/-- The entire low region is readable by the interpreter. -/
theorem readable (fit : a.toNat + n ≤ 0x1000000) : Span permissions.readable a n :=
  interval (by omega) fun _ _ hi => .inl (hi.trans_le fit)

/-- The call stack admits local stores, including the nested reader frame. -/
theorem writable (lo : 0x7000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x8000) :
    Span permissions.writable a n :=
  interval (by omega) fun _ start stop => .inr (.inl ⟨lo.trans start, stop.trans_le hi⟩)

/-- The preceding writes miss ranges outside the stack and status word. -/
theorem outside (ok : a.toNat + n ≤ 2 ^ 64 ∧
    (a.toNat + n ≤ 0x7000 ∨ 0x8000 ≤ a.toNat) ∧
    (a.toNat + n ≤ 0x4000 ∨ 0x4004 ≤ a.toNat)) : Outside sp (regs 15) a n :=
  VerifyWitness.outside ok

/-- Aligned data reads below the fixture bound are permitted. -/
theorem access (ok : a.toNat % n = 0 ∧ a.toNat + n ≤ 0x1000000) :
    DataAccess permissions.readable a n :=
  ⟨ok.1, readable ok.2⟩

/-- Halfword-aligned instructions in the linked text region may execute. -/
theorem executable (part : Images a code)
    (ok : a.toNat % 2 = 0 ∧ 0x60000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0x900000) :
    TextAccess permissions a code.size :=
  ⟨ok.1, interval (by omega) fun _ lo hi => ⟨ok.2.1.trans lo, hi.trans_le ok.2.2,
    a, code, part, lo, hi⟩⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

include small in
/-- Each listed text image in the code interval is executable, protected
and disjoint from the verifier's writes. -/
theorem text (part : Images a code) (i : Nat)
    (idx : (parts bytes)[i]? = some (.image a code))
    (ok : a.toNat % 2 = 0 ∧ 0x60000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0x900000) :
    LoadedText permissions live (memory bytes) sp (regs 15) a code :=
  ⟨Segment.mappedWith (ordered small) idx, executable part ok, outside (by omega), kept (by omega)⟩

include small in
/-- The verifier has a mapped stub and a resolved target at the stated slot. -/
theorem loaded : Loaded permissions (memory bytes) 0 sp (regs 15) fill := by
  obtain ⟨verify, ex, safe, _⟩ :=
    text small .verify (imageIndex coreRV64VerifyScriptBase) rfl (by decide +kernel)
  obtain ⟨stub, exec, apart, _⟩ :=
    text small .memset (imageIndex coreRV64MemsetPLTBase) rfl (by decide +kernel)
  exact ⟨verify, ex, safe, stub, exec, apart, access (by decide),
    Segment.readFieldWith (i := imageIndex coreRV64MemsetSlot) (ordered small) rfl,
    outside (by decide), by decide⟩

omit supplied in
/-- The aligned verifier and interpreter frames lie inside the supplied stack. -/
theorem frames : Frames permissions sp :=
  ⟨readable (by decide), writable (by decide) (by decide), by decide,
    readable (by decide), writable (by decide) (by decide)⟩

include small in
/-- Every listed guard byte is one. -/
theorem initialized (i : Nat) (idx : (parts bytes)[i]? = some (.image a #[1])) :
    readLE (memory bytes) a 1 ≠ 0 := by
  have first := Segment.mappedWith (fallback := supplied.bytes) (ordered small) idx 0 (by decide)
  rw [BitVec.add_zero] at first
  rw [readByte, show (memory bytes) a = 1 from first]
  decide

include small in
/-- The static empty witness has already been initialized. -/
theorem ready : WitnessReady permissions (memory bytes) 0 sp :=
  ⟨access (by decide), initialized small (imageIndex coreRV64WitnessGuard) rfl, away (by decide)⟩

include small in
/-- The linked cell points to the caller's canary. -/
theorem cell : readLE (memory bytes) (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028 :=
  Segment.readFieldWith (i := imageIndex 0xd04a98) (ordered small) rfl

include small in
/-- Every helper sees the same initial canary. -/
theorem canary : readLE (memory bytes) 0x6028 8 = 0xc0ffee :=
  Segment.readFieldWith (i := imageIndex 0x6028) (ordered small) rfl

end BtcLean.Impl.ISA.RV64.VerifySequenceFixture
