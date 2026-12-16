import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputSent
import BtcLean.Impl.ISA.RV64.ExecuteSerializerOutputsCall

/-!
  # The RV64 output loop cursor

  Checked claims:
  * The effective output slice supplies both the pointer and count.
  * Every cursor carries the already serialized prefix.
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

/-- The nonexceptional output length is determined by the original
count, input index and measured signing method. -/
def outputCount (body : TxBody) (i : Nat) (method : UInt8) : Nat :=
  TxCopy.outputCount i body.outputs.val.length method.toUInt32

/-- The live loop state immediately before the signed bound test. -/
structure OutputCursor (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (t : State) : Prop where
  /-- The upper caller and every edited field are still available. -/
  ctx : WireBody baseMem tx i h sig method ptr t.mem
  /-- The live receiver contains the full input vector, output count and first n rows. -/
  ready : WireWriter t.mem (SerializerOutputs.bytes ctx.effective n)
  /-- The next instruction checks the signed count before dereferencing. -/
  pc : t.pc = btcdRV64TxEncodeBodyBase + 430
  /-- Both stack and goroutine registers retain the current caller. -/
  caller : t.regs 2 = bodySP ∧ t.regs 27 = 0x6000
  /-- The transaction argument has been loaded from the earlier call. -/
  source : t.regs 5 = signingSP + 72
  /-- The slot pointer is relative to the actual effective slice base. -/
  slot : t.regs 6 = readLE t.mem (signingSP + 104) 8 + word (8 * n)
  /-- The comparison uses the measured effective length. -/
  count : t.regs 7 = word (outputCount tx.body i method)
  /-- The length survives in the body frame between calls. -/
  saved : readLE t.mem (bodySP + 88) 8 = word (outputCount tx.body i method)
  /-- The current output index equals the number of transmitted records. -/
  index : t.regs 8 = word n

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
