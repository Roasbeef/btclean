import BtcLean.Impl.ISA.ScriptErrorInfo
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierExtras

/-!
  # The x86-64 parser outcome targets

  Checked claims:
  * Both arms see their real code and typed data.
  * The parse error's concrete type differs from the allocation target.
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

variable {method : UInt8} {b d q r : State}

open BtcLean.Impl.ISA.RV64.EngineWitness (high)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- The two calls use the linked CHECKSIG body in the same address
space as the verifier, allocator, classifier and type headers. -/
structure RouteCode (m : Memory) : Prop where
  /-- The caller retains the actual opcode. -/
  handler : Loaded live old m btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig
    (UserSpan permissions.executable btcdAMD64OpcodeCheckSigBase btcdAMD64OpcodeCheckSig.size)
  /-- The selected verifier has its linked code. -/
  verify : Loaded live old m btcdAMD64SigVerifierVerifyBase btcdAMD64SigVerifierVerify
    (UserSpan permissions.executable btcdAMD64SigVerifierVerifyBase btcdAMD64SigVerifierVerify.size)
  /-- The allocation request reaches its helper. -/
  allocate : Loaded live old m btcdAMD64NewObjectBase btcdAMD64NewObject
    (UserSpan permissions.executable btcdAMD64NewObjectBase btcdAMD64NewObject.size)
  /-- The error classifier is executable. -/
  classify : Loaded live old m btcdAMD64ErrorsAsBase btcdAMD64ErrorsAs
    (UserSpan permissions.executable btcdAMD64ErrorsAsBase btcdAMD64ErrorsAs.size)
  /-- The descriptor includes the struct size. -/
  target : Loaded live old m btcdAMD64ScriptErrorTypeBase btcdAMD64ScriptErrorType
    (UserSpan permissions.readable btcdAMD64ScriptErrorTypeBase btcdAMD64ScriptErrorType.size)
  /-- The pointer descriptor identifies the target type. -/
  pointer : Loaded live old m btcdAMD64ScriptErrorPointerTypeBase btcdAMD64ScriptErrorPointerType
    (UserSpan permissions.readable btcdAMD64ScriptErrorPointerTypeBase
      btcdAMD64ScriptErrorPointerType.size)
  /-- The script-error interface table is present. -/
  table : Loaded live old m btcdAMD64ErrorITabBase btcdAMD64ErrorITab
    (UserSpan permissions.readable btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size)
  /-- The parse error has a different concrete type. -/
  source : Loaded live old m btcdAMD64ErrorStringITabBase btcdAMD64ErrorStringITab
    (UserSpan permissions.readable btcdAMD64ErrorStringITabBase btcdAMD64ErrorStringITab.size)

/-- The selected transaction layout supplies all eight ranges. -/
theorem routeCode {pk : List UInt8}
    (ok : Segment.Installed m (DigestLayout.parts i count sig pk))
    (data : Segment.Installed m verifierData)
    (extra : Segment.Installed m verifierExtras) : RouteCode m := by
  have typed {addr : Word} {bytes : Array (BitVec 8)} (image : Mapped addr bytes m)
      (bounds : old.toNat + 296 ≤ addr.toNat ∧ addr.toNat + bytes.size ≤ 0x4000000) :
      Loaded live old m addr bytes (UserSpan permissions.readable addr bytes.size) :=
    ⟨image, readable (by omega), high (by omega) bounds.2,
      separate (by decide) (by omega) (.inl bounds.1)⟩
  exact ⟨DigestLayout.codeIn ok 32 rfl (by decide +kernel),
    DigestLayout.codeIn ok 35 rfl (by decide +kernel),
    DigestLayout.codeIn ok 13 rfl (by decide +kernel), errorsAsCode extra,
    typed (scriptDescriptor ok extra) (by decide +kernel),
    typed (extra.mapped (i := 1) rfl) (by decide +kernel),
    typed (ok.mapped (i := 53) rfl) (by decide +kernel),
    typed (data.mapped (i := 1) rfl) (by decide +kernel)⟩

/-- Updates preserving the caller's live set retain all eight loaded ranges. -/
theorem RouteCode.after (code : RouteCode m) (kept : Core.Heap.Preserved live old 296 m heap) :
    RouteCode heap :=
  ⟨code.handler.after kept, code.verify.after kept, code.allocate.after kept,
    code.classify.after kept, code.target.after kept, code.pointer.after kept,
    code.table.after kept, code.source.after kept⟩

/-- The target has size 24 and a different concrete type from the parse error. -/
theorem RouteCode.info (code : RouteCode m) :
    ScriptErrorInfo m btcdAMD64ScriptErrorTypeBase btcdAMD64ScriptErrorPointerTypeBase
      btcdAMD64ErrorITabBase btcdAMD64ErrorStringITabBase := by
  apply ScriptErrorInfo.amd64 _ _ code.pointer.1 code.table.1 code.source.1
  · exact (Btcd.RiscV.Text.readText (by decide +kernel) code.target.1 0 8
      (by decide +kernel)).trans (by decide +kernel)
  exact region_mapped code.target.1 8 16

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
