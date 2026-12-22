import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCallbackMessage

/-!
  # The selected RV64 transaction serialization callback

  Checked claims:
  * The reached receiver and dynamic writer are the actual arguments.
  * The same state supplies the modified transaction and captured method.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- The checked driver call and the fields for the serializer all refer
to one original transaction at the original input index. -/
structure CallbackAt (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (e f : State) : Prop where
  /-- The call uses the pointer loaded through the closure. -/
  call : CallbackCall e f
  /-- The selected commitment is exactly 20 bytes. -/
  size : h.length = 20
  /-- Both edited arrays and the scripts are readable. -/
  data : SerializerData tx.body i method ptr (LegacyInputs.keyHashScript h sig size) f.mem
  /-- The first argument gives the writer's actual dynamic table. -/
  table : WriterWords f.mem (f.regs 10)
  /-- The second argument points to the independent SHA-256 initial state. -/
  initial : HashInitial f.mem (f.regs 11)
  /-- The captured transaction pointer is the local edited body. -/
  address : readLE f.mem (f.regs 26 + 8) 8 = signingSP + 72
  /-- The method is exactly the original full signing word. -/
  tag : (readLE f.mem (f.regs 26 + 16) 4).truncate 32 = method.toUInt32.toBitVec
  /-- The retained result pointer names the previously allocated array. -/
  output : readLE f.mem (signingSP + 232) 8 = singlePtr
  /-- The measured fields still encode the original signing message. -/
  message : SigningMessage tx i h sig method f.mem (f.regs 26)

/-- The linked hash driver invokes the callback on the edited transaction. -/
theorem TableState.callbackOfLayout {source : Memory}
    (state : TableState x e) (grant : TableGrant scratch d e)
    (writer : SigningWriter tx i h signature.data method w b x)
    (site : LegacyHashAt source
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (layout : SigningLayout source tx.body i input sig h) (size : h.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ f, CallbackAt tx i h signature.data method (u.regs 10) e f := by
  obtain ⟨f, call⟩ := state.invoke grant writer
  have frame : TableFrame x.mem f.mem := call.mem.symm ▸ state.frame
  have data := frame.transactionOfLayout writer.held site cut exit entry copied ready
    selected script layout size regular
  obtain ⟨addr, tag, result⟩ := call.capture state writer
  refine ⟨f, call, size, data, ?_, ?_, addr, tag, result, data.message addr tag⟩
  · rw [call.mem, call.args.1]
    exact state.words
  rw [call.mem, call.args.2]
  exact state.initial

/-- The assertion reply supplies the actual writer invocation and its
retained transaction, including both possible scriptCode sources. -/
theorem TableState.callback (state : TableState x e) (grant : TableGrant scratch d e)
    (writer : SigningWriter tx i h signature.data method w b x)
    (site : LegacyHashAt (verifierMemory tx.body i input sig h)
      tx.body i h signature.data method j s u)
    (cut : SigningCut u v 116) (exit : StripReturned (u.regs 10) (keyHashCode h signature.data) v t)
    (entry : CloneAt tx.body i method (u.regs 10) (keyHashCode h signature.data) t c)
    (copied : CloneCopied tx.body i method (u.regs 10) (keyHashCode h signature.data) c y z)
    (ready : SigningReady tx.body i method (u.regs 10) (keyHashCode h signature.data).length z w)
    (selected : tx.body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ f, CallbackAt tx i h signature.data method (u.regs 10) e f := by
  exact TableState.callbackOfLayout state grant writer site cut exit entry copied ready selected
    script (.fixture site.tx unlock size input) size regular

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
