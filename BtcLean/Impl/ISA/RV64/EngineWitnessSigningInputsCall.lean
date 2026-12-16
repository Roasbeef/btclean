import BtcLean.Impl.ISA.RV64.EngineWitnessSigningInputsSave

/-!
  # The measured RV64 input arguments

  Checked claims:
  * The earlier serializer layout supplies the complete linked input writer.
  * Every input call presents a specific row and the same SHA receiver.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior : List UInt8} {n : Nat}

/-- The installed serializer has the linked input writer in slot eight. -/
theorem SigningSerial.inputMethod (images : SigningSerial m) :
    Loaded live old m btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf
      (TextAccess permissions btcdRV64WriteTxInBufBase btcdRV64WriteTxInBuf.size) :=
  images 8 rfl

/-- The particular input writer entry reached by an active serializer cursor. -/
structure InputInvocation (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8)
    (method : UInt8)
    (ptr : Word) (n : Nat) (t : State) : Prop where
  /-- The saved index and all earlier fields are live in the callee. -/
  held : InputHeld baseMem tx i h sig method ptr n t.mem
  /-- The current receiver carries the complete prefix before input n. -/
  ready : WireWriter t.mem (SerializerInputs.bytes held.ctx.effective n)
  /-- The input helper was selected by the measured JAL. -/
  pc : t.pc = btcdRV64WriteTxInBufBase
  /-- The return site is the immediate error test. -/
  link : t.regs 1 = btcdRV64TxEncodeBodyBase + 350
  /-- The body caller and goroutine registers are live. -/
  caller : t.regs 2 = bodySP ∧ t.regs 27 = 0x6000
  /-- The same writer interface is presented to the helper. -/
  writer : t.regs 10 = writerPtr ∧ t.regs 11 = hashPtr
  /-- The protocol is zero and the transaction version is sign extended. -/
  versions : t.regs 12 = 0 ∧ t.regs 13 = tx.body.version.toBitVec.signExtend 64
  /-- The selected argument is the effective slot's actual copied row. -/
  record : t.regs 14 = TxCopy.row (TxCopy.position i n method.toUInt32)
  /-- The scratch area is the original eight-byte allocation. -/
  slice : t.regs 15 = buffer ∧ t.regs 16 = 8 ∧ t.regs 17 = 8

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
