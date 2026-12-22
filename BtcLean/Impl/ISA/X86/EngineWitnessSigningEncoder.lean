import BtcLean.Impl.ISA.X86.EngineWitnessSigningEncodeFrame

/-!
  # The actual encoder argument and linked code

  Checked claims:
  * The callback reaches BtcEncode with the original edited
    transaction, its real writer and the corresponding caller slots.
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

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}


open BtcLean.Script.Sighash

/-- The base transaction encoder is installed in the same serializer image. -/
theorem SigningSerial.encoder (linked : SigningSerial m) :
    Loaded live old m btcdAMD64TxEncodeBase btcdAMD64TxEncode
      (UserSpan permissions.executable btcdAMD64TxEncodeBase btcdAMD64TxEncode.size) :=
  linked 4 rfl

/-- The checked encoder entry retains the caller frame and transaction. -/
structure SigningEncoder (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (x c y : State) : Prop where
  /-- The linked call begins at the actual callback state. -/
  call : EncodeCall method c y
  /-- The same signing body and its backing remain protected. -/
  frame : HashFrame x.mem y.mem 160
  /-- The serializer group remains installed. -/
  linked : SigningSerial y.mem
  /-- The digest methods and their descriptors remain installed. -/
  methods : DriverImages y.mem
  /-- The stack guard remains readable at its original location. -/
  guard : readLE y.mem (0x6000 + 16) 8 = 0x7000
  /-- The receiver holds the complete signed-body projection. -/
  fields : ∀ h : hash.length = 20, TxRead.body y.mem (y.regs 0) =
    LegacySigning.modified tx.body i (LegacyInputs.keyHashScript hash sig h) method.toUInt32

/-- The callback reaches the encoder with the same edited transaction. -/
theorem SigningCallback.encoderOfLayout {source : Memory}
    (atCall : SigningCallback tx i hash signature.data method x e c)
    (writer : SigningWriter tx i hash signature.data method w g x)
    (site : LegacyHashAt source
      tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 107)
    (exit : StripReturned (u.regs 0) (keyHashCode hash signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a)
    (start : CloneRequest tx.body a b)
    (copy : CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z)
    (ready : SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input)
    (layout : SigningLayout source tx.body i input input.scriptSig.code.val hash)
    (size : hash.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ y, SigningEncoder tx i hash signature.data method x c y := by
  obtain ⟨y, call⟩ := atCall.encode (atCall.call.closure.trans writer.call.arg)
  have keep := call.push.widen.kept (by decide)
  have frame := call.frame atCall
  refine ⟨y, call, frame, SigningSerial.after atCall.linked keep,
    atCall.methods.after keep, ?_, ?_⟩
  · exact (keep _ _ (RV64.EngineWitness.low (by decide))
      (separate (by decide) (by decide) (by decide))).trans atCall.guard
  intro h
  rw [call.args.1]
  exact frame.signingBodyOfLayout writer site cut exit entry start copy ready selected layout size
    regular

/-- The same input, earlier grants and checked callback call now
supply the selected receiver and the installed serializer code. -/
theorem SigningCallback.encoder (atCall : SigningCallback tx i hash signature.data method x e c)
    (writer : SigningWriter tx i hash signature.data method w g x)
    (site : LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
      tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 107)
    (exit : StripReturned (u.regs 0) (keyHashCode hash signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a)
    (start : CloneRequest tx.body a b)
    (copy : CloneCopied tx.body i method (u.regs 0) (keyHashCode hash signature.data) a b z)
    (ready : SigningReady tx.body i method (u.regs 0) (keyHashCode hash signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : hash.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ y, SigningEncoder tx i hash signature.data method x c y := by
  exact SigningCallback.encoderOfLayout atCall writer site cut exit entry start copy ready selected
    (.fixture site.tx unlock size input) size regular

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
