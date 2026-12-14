import BtcLean.Impl.ISA.X86.EngineWitnessDigestLayout

/-!
  # The x86-64 btcd comparison path in memory

  Checked claims:
  * The selected caller supplies both opcode handlers, the comparison,
    the verification code and its read-only data in one ordered image.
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

/-- These executable and readable ranges are disjoint from the
constructor frame and protected across the runtime calls. -/
structure EqualCode (m : Memory) : Prop where
  /-- The scalar comparison code behind the entry is mapped. -/
  body : Loaded live old m btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody
    (UserSpan permissions.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size)
  /-- The Go runtime comparison entry is mapped. -/
  compare : Loaded live old m btcdAMD64MemEqualBase btcdAMD64MemEqual
    (UserSpan permissions.executable btcdAMD64MemEqualBase btcdAMD64MemEqual.size)
  /-- The error message concatenation entry is mapped. -/
  concat : Loaded live old m btcdAMD64ConcatString2Base btcdAMD64ConcatString2
    (UserSpan permissions.executable btcdAMD64ConcatString2Base btcdAMD64ConcatString2.size)
  /-- The truth test is present in the original image. -/
  verify : Loaded live old m btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify
    (UserSpan permissions.executable btcdAMD64AbstractVerifyBase btcdAMD64AbstractVerify.size)
  /-- The comparison handler is executable. -/
  equal : Loaded live old m btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual
    (UserSpan permissions.executable btcdAMD64OpcodeEqualBase btcdAMD64OpcodeEqual.size)
  /-- The wrapper that calls both operations is executable. -/
  handler : Loaded live old m btcdAMD64OpcodeEqualVerifyBase btcdAMD64OpcodeEqualVerify
    (UserSpan permissions.executable btcdAMD64OpcodeEqualVerifyBase btcdAMD64OpcodeEqualVerify.size)
  /-- The allocation for a true result has a readable descriptor. -/
  truth : Loaded live old m btcdAMD64TrueTypeBase btcdAMD64TrueType
    (UserSpan permissions.readable btcdAMD64TrueTypeBase btcdAMD64TrueType.size)
  /-- The failure suffix is readable. -/
  failure : Loaded live old m btcdAMD64VerifyFailedBase btcdAMD64VerifyFailed
    (UserSpan permissions.readable btcdAMD64VerifyFailedBase btcdAMD64VerifyFailed.size)
  /-- The actual opcode name is readable. -/
  name : Loaded live old m btcdAMD64EqualVerifyNameBase btcdAMD64EqualVerifyName
    (UserSpan permissions.readable btcdAMD64EqualVerifyNameBase btcdAMD64EqualVerifyName.size)
  /-- The enabled-opcode switch reads its target from this table. -/
  table : Loaded live old m btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets
    (UserSpan permissions.readable btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets.size)

/-- Every region remains mapped across a transfer preserving the caller's live set. -/
theorem EqualCode.after {heap : Memory} (code : EqualCode m)
    (kept : Core.Heap.Preserved live old 296 m heap) : EqualCode heap :=
  ⟨code.body.after kept, code.compare.after kept, code.concat.after kept,
    code.verify.after kept, code.equal.after kept, code.handler.after kept,
    code.truth.after kept, code.failure.after kept, code.name.after kept, code.table.after kept⟩

/-- The comparison, handlers and auxiliary data all come from the
same linked executable as the earlier hash computation. -/
theorem equalCodeIn {pk : List UInt8}
    (ok : Segment.Installed m (DigestLayout.parts i count sig pk)) :
    EqualCode m := by
  have data {a : Word} {bytes : Array (BitVec 8)} (j : Nat)
      (idx : (DigestLayout.parts i count sig pk)[j]? = some (.image a bytes))
      (bounds : old.toNat + 296 ≤ a.toNat ∧ a.toNat + bytes.size ≤ 0x4000000) :
      Loaded live old m a bytes
        (UserSpan permissions.readable a bytes.size) :=
    ⟨ok.mapped idx, readable (by omega), RV64.EngineWitness.high (by omega) bounds.2,
      separate (by decide) (by omega) (.inl bounds.1)⟩
  exact ⟨DigestLayout.codeIn ok 10 rfl (by decide +kernel),
    DigestLayout.codeIn ok 11 rfl (by decide +kernel),
    DigestLayout.codeIn ok 14 rfl (by decide +kernel),
    DigestLayout.codeIn ok 28 rfl (by decide +kernel),
    DigestLayout.codeIn ok 29 rfl (by decide +kernel),
    DigestLayout.codeIn ok 30 rfl (by decide +kernel),
    data 46 rfl (by decide +kernel), data 50 rfl (by decide +kernel),
    data 51 rfl (by decide +kernel), data 54 rfl (by decide +kernel)⟩

/-- The zero-filled loader supplies the same equality code and data. -/
theorem equalCode {pk : List UInt8}
    (ok : Segment.ordered 0 (DigestLayout.parts i count sig pk) = true) :
    EqualCode (DigestLayout.memory i count sig pk) :=
  equalCodeIn (.stock ok)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
