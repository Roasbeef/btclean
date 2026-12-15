import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierExtras
import BtcLean.Impl.ISA.ScriptErrorInfo

/-!
  # Code and type data for both RV64 verifier branches

  Checked claims:
  * Both branches use the same installed and preserved images.
  * The parser error and the requested target have distinct dynamic types.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {count : Nat} {pk : List UInt8}

private abbrev targetCode (m : Memory) (a : Word) (bytes : Array (BitVec 8)) : Prop :=
  Loaded live old m a bytes (TextAccess permissions a bytes.size)

private abbrev typeBytes (m : Memory) (a : Word) (bytes : Array (BitVec 8)) : Prop :=
  Loaded live old m a bytes (Span permissions.readable a bytes.size)

/-- The CHECKSIG handler, verifier and error path all refer to
the code and Go type data at their original linked addresses. -/
structure RouteCode (m : Memory) : Prop where
  /-- The handler continues from its interface test. -/
  handler : targetCode m btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig
  /-- The nil arm calls the actual verifier method. -/
  verify : targetCode m btcdRV64SigVerifierVerifyBase btcdRV64SigVerifierVerify
  /-- A non-nil interface requests a new script error. -/
  allocate : targetCode m btcdRV64NewObjectBase btcdRV64NewObject
  /-- The allocator is reached through this trampoline. -/
  allocJump : targetCode m btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline
  /-- The wrapped-error classifier is executable. -/
  classify : targetCode m btcdRV64ErrorsAsBase btcdRV64ErrorsAs
  /-- The classifier uses its own trampoline. -/
  classJump : targetCode m btcdRV64ErrorsAsTrampolineBase btcdRV64ErrorsAsTrampoline
  /-- The struct descriptor includes the allocation size. -/
  target : typeBytes m btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType
  /-- The target pointer type refers to the same script error. -/
  pointer : typeBytes m btcdRV64ScriptErrorPointerTypeBase btcdRV64ScriptErrorPointerType
  /-- The interface table identifies the script-error type. -/
  table : typeBytes m btcdRV64ErrorITabBase btcdRV64ErrorITab
  /-- The incoming error has a separate concrete interface table. -/
  source : typeBytes m btcdRV64ErrorStringITabBase btcdRV64ErrorStringITab

/-- The original caller and the supplemental lists supply
every range needed on both branches. -/
theorem routeCode (ok : Segment.Installed m (DigestLayout.parts i count sig pk))
    (images : Segment.Installed m verifierImages)
    (data : Segment.Installed m verifierData)
    (extra : Segment.Installed m verifierExtras) : RouteCode m := by
  have typed {addr : Word} {bytes : Array (BitVec 8)}
      (image : Text.Mapped addr bytes m)
      (bounds : old.toNat + 296 ≤ addr.toNat ∧ addr.toNat + bytes.size ≤ 0x4000000) :
      typeBytes m addr bytes :=
    ⟨image, readable (by omega), high (by omega) bounds.2,
      separate (by decide) (by omega) (.inl bounds.1)⟩
  have equal := equalCodeIn ok
  exact ⟨DigestLayout.codeIn ok 36 rfl (by decide +kernel),
    verifierCode images 4 rfl, equal.allocate, equal.allocateJump,
    extraCode extra 0 rfl (by decide +kernel), extraCode extra 1 rfl (by decide +kernel),
    typed (scriptDescriptor ok extra) (by decide +kernel),
    typed (extra.mapped (i := 2) rfl) (by decide +kernel),
    typed (ok.mapped (i := 55) rfl) (by decide +kernel),
    typed (data.mapped (i := 1) rfl) (by decide +kernel)⟩

/-- All ten ranges survive any updates preserving the enclosing
client's code, data and caller frame. -/
theorem RouteCode.after (code : RouteCode m) (hold : Core.Heap.Preserved live old 296 m heap) :
    RouteCode heap :=
  ⟨code.handler.after hold, code.verify.after hold, code.allocate.after hold,
    code.allocJump.after hold, code.classify.after hold, code.classJump.after hold,
    code.target.after hold, code.pointer.after hold, code.table.after hold,
    code.source.after hold⟩

/-- The reached allocation has size 24, and the runtime type
of the incoming parse error differs from the target's concrete type. -/
theorem RouteCode.info (code : RouteCode m) :
    ScriptErrorInfo m btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorPointerTypeBase
      btcdRV64ErrorITabBase btcdRV64ErrorStringITabBase := by
  apply ScriptErrorInfo.rv64 _ _ code.pointer.1 code.table.1 code.source.1
  · exact (Text.readText (by decide +kernel) code.target.1 0 8 (by decide +kernel)).trans
      (by decide +kernel)
  exact region_mapped code.target.1 8 16

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
