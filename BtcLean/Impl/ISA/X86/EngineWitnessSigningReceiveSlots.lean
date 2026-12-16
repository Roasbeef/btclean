import BtcLean.Impl.ISA.X86.EngineWitnessSigningReceiveCall

/-!
  # Saved encoder arguments and both links

  Checked claims:
  * Each of the five arguments and the original signing method
    remain readable at the receive entry.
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

open BtcLean.Impl.Btcd.RiscV (readLE_store32)

/-- The fields needed by BtcEncode after selecting an eight-byte buffer. -/
structure SerializerSlots (method : UInt8) (m : Memory) : Prop where
  /-- The earlier BP is in the last word below the return. -/
  saved : readLE m (serializerSP + 152) 8 = encodeSP + 64
  /-- The original call points back to the signing callback. -/
  link : readLE m encodeSP 8 = btcdAMD64CalcSignatureHashFuncBase + 60
  /-- The transaction pointer names the edited body. -/
  tx : readLE m (serializerSP + 168) 8 = signingSP + 72
  /-- The first interface word names the table. -/
  table : readLE m (serializerSP + 176) 8 = writerPtr
  /-- The second names the initialized SHA receiver. -/
  receiver : readLE m (serializerSP + 184) 8 = hashPtr
  /-- The protocol field is zero. -/
  protocol : (readLE m (serializerSP + 192) 4).truncate 32 = 0
  /-- The encoding selector is one. -/
  mode : (readLE m (serializerSP + 196) 4).truncate 32 = 1
  /-- The callback keeps the complete method outside these slots. -/
  tag : (readLE m (encodeSP + 56) 4).truncate 32 = method.toUInt32.toBitVec
  /-- The higher driver and callback retain their original saved slots. -/
  upper : CallbackSlots m

/-- The nested receive cannot change bytes outside the caller frame. -/
theorem ReceiveCall.frame (call : ReceiveCall y k) :
    Framed y.mem k.mem (serializerSP - 8) 208 := by
  rw [call.mem]
  exact receiveStack_frame _

/-- The receive preserves all seven higher words and the method
stored by the original callback. -/
theorem ReceiveCall.slots (call : ReceiveCall y k) (enc : EncodeCall method c y) :
    SerializerSlots method k.mem := by
  obtain ⟨link, tag, _⟩ := callbackStack_words c.mem method
  rw [← enc.mem] at link tag
  constructor
  case upper =>
    unfold CallbackSlots
    simp (disch := exact separate (by decide) (by decide) (by decide)) only [call.frame _ _]
    exact enc.upper
  case tag => rw [call.frame _ _ (separate (by decide) (by decide) (by decide)), tag]
  all_goals
    rw [call.mem]
    dsimp only [receiveStack, serializerReceiveMem, clearPair, serializerReady,
      serializerLocals, serializerSaved, serializerStartMem, serializerArguments]
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [DisjointRead.read_store, readLE_store64, readLE_store32, link]
    <;> rfl

/-- The pushed link at RSP and the nil slice at AX are actual
readbacks of the checked call and its preceding stores. -/
theorem ReceiveCall.locals (call : ReceiveCall y k) :
    readLE k.mem (k.regs 4) 8 = btcdAMD64TxEncodeBase + 120 ∧
    readLE k.mem (k.regs 0) 8 = 0 ∧ readLE k.mem (k.regs 0 + 8) 8 = 0 ∧
    readLE k.mem (k.regs 0 + 16) 8 = 0 := by
  rw [call.caller.1, call.dst, call.mem]
  dsimp only [receiveStack, serializerReceiveMem, clearPair]
  refine ⟨readLE_store64 .., ?_, ?_, ?_⟩
  · iterate 3 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact readLE_store64 ..
  · iterate 2 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    exact readLE_store64 ..
  rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  exact readLE_store64 ..

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
