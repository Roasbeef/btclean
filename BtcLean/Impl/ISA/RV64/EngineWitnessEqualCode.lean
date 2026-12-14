import BtcLean.Impl.ISA.RV64.EngineWitnessDigestLayout
import BtcLean.Impl.ISA.TrueInfo

/-!
  # The RV64 equality and verification images

  Checked claims:
  * The same ordered layout supplies the handler, both helpers,
    the comparison, all call targets and both text fragments.
  * Each image survives transfers that protect the live bytes
    outside the constructor frame.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig pk : List UInt8} {m heap : Memory}

private abbrev codeAt (m : Memory) (a : Word) (bytes : Array (BitVec 8)) : Prop :=
  Loaded live old m a bytes (TextAccess permissions a bytes.size)

private abbrev dataAt (m : Memory) (a : Word) (bytes : Array (BitVec 8)) : Prop :=
  Loaded live old m a bytes (Span permissions.readable a bytes.size)

/-- All linked ranges required by the comparison and both continuations
are present in the caller at their original virtual addresses. -/
structure EqualCode (m : Memory) : Prop where
  /-- The twenty-byte comparison loop is executable. -/
  compare : codeAt m btcdRV64MemEqualBase btcdRV64MemEqual
  /-- The error boxing entry is executable. -/
  conv : codeAt m btcdRV64ConvTBase btcdRV64ConvT
  /-- The true-byte allocator entry is executable. -/
  allocate : codeAt m btcdRV64NewObjectBase btcdRV64NewObject
  /-- The two-string concatenation entry is executable. -/
  concat : codeAt m btcdRV64ConcatString2Base btcdRV64ConcatString2
  /-- The comparison trampoline is executable. -/
  compareJump : codeAt m btcdRV64MemEqualTrampolineBase btcdRV64MemEqualTrampoline
  /-- The allocation trampoline is executable. -/
  allocateJump : codeAt m btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline
  /-- The boxing trampoline is executable. -/
  convJump : codeAt m btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline
  /-- The string trampoline is executable. -/
  concatJump : codeAt m btcdRV64ConcatString2TrampolineBase btcdRV64ConcatString2Trampoline
  /-- The verification helper is executable. -/
  verify : codeAt m btcdRV64AbstractVerifyBase btcdRV64AbstractVerify
  /-- The two-pop comparison handler is executable. -/
  equal : codeAt m btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual
  /-- The combined handler is executable. -/
  handler : codeAt m btcdRV64OpcodeEqualVerifyBase btcdRV64OpcodeEqualVerify
  /-- The Boolean pop is executable. -/
  pop : codeAt m btcdRV64PopBoolBase btcdRV64PopBool
  /-- The indexed stack removal is executable. -/
  nip : codeAt m btcdRV64NipNBase btcdRV64NipN
  /-- The element descriptor is readable. -/
  byte : dataAt m btcdRV64ByteTypeBase btcdRV64ByteType
  /-- The one-byte array descriptor is readable. -/
  truth : dataAt m btcdRV64TrueTypeBase btcdRV64TrueType
  /-- The error suffix is readable. -/
  suffix : dataAt m btcdRV64VerifyFailedBase btcdRV64VerifyFailed
  /-- The name of OP_EQUALVERIFY is readable. -/
  name : dataAt m btcdRV64EqualVerifyNameBase btcdRV64EqualVerifyName

/-- The actual constructor layout supplies every text and data range. -/
theorem equalCodeIn {initial : Memory}
    (ok : Segment.Installed initial (DigestLayout.parts i count sig pk)) :
    EqualCode initial := by
  have data {a : Word} {bytes : Array (BitVec 8)} (j : Nat)
      (idx : (DigestLayout.parts i count sig pk)[j]? = some (.image a bytes))
      (bounds : old.toNat + 296 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x4000000) :
      dataAt initial a bytes :=
    ⟨Segment.Installed.mapped ok idx, readable (by omega), high (by omega) bounds.2,
      separate (by decide) (by omega) (.inl bounds.1)⟩
  exact ⟨DigestLayout.codeIn ok 10 rfl (by decide +kernel),
    DigestLayout.codeIn ok 11 rfl (by decide +kernel),
    DigestLayout.codeIn ok 12 rfl (by decide +kernel),
    DigestLayout.codeIn ok 13 rfl (by decide +kernel),
    DigestLayout.codeIn ok 16 rfl (by decide +kernel),
    DigestLayout.codeIn ok 17 rfl (by decide +kernel),
    DigestLayout.codeIn ok 18 rfl (by decide +kernel),
    DigestLayout.codeIn ok 20 rfl (by decide +kernel),
    DigestLayout.codeIn ok 32 rfl (by decide +kernel),
    DigestLayout.codeIn ok 33 rfl (by decide +kernel),
    DigestLayout.codeIn ok 34 rfl (by decide +kernel),
    DigestLayout.codeIn ok 40 rfl (by decide +kernel),
    DigestLayout.codeIn ok 41 rfl (by decide +kernel),
    data 46 rfl (by decide +kernel),
    data 48 rfl (by decide +kernel),
    data 52 rfl (by decide +kernel),
    data 53 rfl (by decide +kernel)⟩

/-- The original caller specializes this path to its initial memory. -/
theorem equalCode (ok : Segment.ordered 0 (DigestLayout.parts i count sig pk) = true) :
    EqualCode (DigestLayout.memory i count sig pk) :=
  equalCodeIn (.stock ok)

/-- A transfer preserving live reads keeps the checked set of images. -/
theorem EqualCode.after (images : EqualCode m)
    (kept : Core.Heap.Preserved live old 296 m heap) : EqualCode heap :=
  ⟨images.compare.after kept, images.conv.after kept,
    images.allocate.after kept, images.concat.after kept,
    images.compareJump.after kept, images.allocateJump.after kept,
    images.convJump.after kept, images.concatJump.after kept,
    images.verify.after kept, images.equal.after kept,
    images.handler.after kept, images.pop.after kept,
    images.nip.after kept, images.byte.after kept,
    images.truth.after kept, images.suffix.after kept,
    images.name.after kept⟩


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
