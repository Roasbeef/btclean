import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireStack

/-!
  # The RV64 outpoint writer entry

  Checked claims:
  * The installed serializer provides the measured outpoint helper.
  * An active row gives a readable first byte for both Go nil checks.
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

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The eighth installed serializer method is the outpoint writer. -/
theorem SigningSerial.pointMethod (images : SigningSerial m) :
    Loaded live old m btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf
      (TextAccess permissions btcdRV64WriteOutPointBufBase btcdRV64WriteOutPointBuf.size) :=
  images 7 rfl

/-- The first byte read follows from the actual complete row grant. -/
theorem InputHeld.firstByte (held : InputHeld baseMem tx i h sig method ptr n m) :
    DataAccess held.ctx.space.outputs.grant.readable
      (TxCopy.row (TxCopy.position i n method.toUInt32)) 1 :=
  ⟨Nat.mod_one _, by simpa using held.row.1.field 0 1 (by decide)⟩

/-- The outpoint is written in place, beginning at the effective row. -/
structure PointInvocation (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8)
    (method : UInt8)
    (ptr : Word) (n : Nat) (t : State) : Prop where
  /-- The effective input and caller slots are still present. -/
  held : InputHeld baseMem tx i h sig method ptr n t.mem
  /-- The stream prefix precedes this input. -/
  ready : WireWriter t.mem (SerializerInputs.bytes held.ctx.effective n)
  /-- The input writer retained its own arguments and link. -/
  slots : WireInputSlots t.mem (t.regs 14)
  /-- The linked call reached the measured outpoint writer. -/
  pc : t.pc = btcdRV64WriteOutPointBufBase
  /-- The outpoint return targets the first error test. -/
  link : t.regs 1 = btcdRV64WriteTxInBufBase + 80
  /-- The checked input stack and thread are current. -/
  caller : t.regs 2 = wireInputSP ∧ t.regs 27 = 0x6000
  /-- The same writer is forwarded. -/
  writer : t.regs 10 = writerPtr ∧ t.regs 11 = hashPtr
  /-- The protocol and transaction versions are unchanged. -/
  versions : t.regs 12 = 0 ∧ t.regs 13 = tx.body.version.toBitVec.signExtend 64
  /-- The previous hash is at the start of the effective record. -/
  record : t.regs 14 = TxCopy.row (TxCopy.position i n method.toUInt32)
  /-- The allocation is retained with its original length and capacity. -/
  slice : t.regs 15 = buffer ∧ t.regs 16 = 8 ∧ t.regs 17 = 8

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
