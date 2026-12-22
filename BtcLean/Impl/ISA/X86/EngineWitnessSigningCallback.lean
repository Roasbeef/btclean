import BtcLean.Impl.ISA.X86.EngineWitnessSigningCallbackMessage

/-!
  # The entire x86-64 signing callback entry

  Checked claims:
  * Both halves of the received io.Writer, the live signing
    transaction and the four-byte method occur in the same state.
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

/-- The reached callback has a live writer and the selected message. -/
structure SigningCallback (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (x e c : State) : Prop where
  /-- The call reads its target from the original closure. -/
  call : CallbackCall x e c
  /-- All driver changes fit below the signing body and in the fresh records. -/
  frame : HashFrame x.mem c.mem 160
  /-- The callback retains the serializer code. -/
  linked : SigningSerial c.mem
  /-- The digest methods and their descriptors remain installed. -/
  methods : DriverImages c.mem
  /-- The caller's stack guard is unchanged. -/
  guard : readLE c.mem (0x6000 + 16) 8 = 0x7000
  /-- The two return words and the intervening frame pointer survive. -/
  links : readLE c.mem driverSP 8 = btcdAMD64DoubleHashRawBase + 165 ∧
    readLE c.mem (driverSP + 104) 8 = signingSP + 240 ∧
    readLE c.mem signingSP 8 = btcdAMD64CalcSignatureHashBase + 668
  /-- The caller still has its result allocation. -/
  buffer : readLE c.mem (signingSP + 232) 8 = singlePtr
  /-- DX references the callback's own address, the message and its method. -/
  capture : readLE c.mem (c.regs 2) 8 = c.pc ∧
    readLE c.mem (c.regs 2 + 8) 8 = signingSP + 72 ∧
    (readLE c.mem (c.regs 2 + 16) 4).truncate 32 = method.toUInt32.toBitVec
  /-- AX references the actual interface table with its linked Write entry. -/
  table : readLE c.mem (c.regs 0) 8 = btcdAMD64WriterTypeBase ∧
    readLE c.mem (c.regs 0 + 8) 8 = btcdAMD64ShaDigestPointerTypeBase ∧
    readLE c.mem (c.regs 0 + 16) 8 = 0 ∧
    readLE c.mem (c.regs 0 + 24) 8 = btcdAMD64ShaWriteBase
  /-- BX references the initialized SHA-256 object. -/
  initial : HashInitial c.mem (c.regs 3)
  /-- The captured body contains the exact signing edits. -/
  fields : ∀ h : hash.length = 20, TxRead.body c.mem (readLE c.mem (c.regs 2 + 8) 8) =
    LegacySigning.modified tx.body i (LegacyInputs.keyHashScript hash sig h) method.toUInt32
  /-- The two captures reconstruct the independent preimage and digest. -/
  message : SigningMessage tx i hash sig method c.mem (c.regs 2)
  /-- The driver has saved this digest receiver for its next hash. -/
  driver : readLE c.mem (driverSP + 96) 8 = hashPtr

/-- The writer invokes the linked callback with the selected message. -/
theorem WriterGrant.invokeOfLayout {source : Memory}
    (grant : WriterGrant scratch d e) (state : TableState x e)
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
    ∃ c, SigningCallback tx i hash signature.data method x e c := by
  obtain ⟨c, call⟩ := grant.callback writer state
  have keep := call.push.widen.kept (by decide)
  obtain ⟨fields, message⟩ := call.messageOfLayout state writer site cut exit entry start copy ready
    selected layout size regular
  refine ⟨c, call, call.frame state, SigningSerial.after state.linked keep,
    state.methods.after keep, ?_, call.links state, call.buffer state writer,
    call.capture state writer, call.table grant, ?_, fields, message,
    (call.push.read (by decide) (by decide)).trans state.args.2⟩
  · exact (keep _ _ (RV64.EngineWitness.low (by decide))
      (separate (by decide) (by decide) (by decide))).trans state.guard
  rw [call.args.2]
  exact call.push.digest state.initial

/-- Every admitted writer reply reaches the actual callback with
the selected message and initialized writer in the same memory. -/
theorem WriterGrant.invoke (grant : WriterGrant scratch d e) (state : TableState x e)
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
    ∃ c, SigningCallback tx i hash signature.data method x e c := by
  exact WriterGrant.invokeOfLayout grant state writer site cut exit entry start copy ready selected
    (.fixture site.tx unlock size input) size regular

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
