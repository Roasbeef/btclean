import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireIndex

/-!
  # The RV64 input writer after a successful nested return

  Checked claims:
  * The current row and input arguments are available after the prior helper.
  * The live receiver carries the ordered prefix through the current field.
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

/-- The active input and saved words at a successful input helper return. -/
structure InputPort (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (prior : List UInt8) (site : Word) (s : State) : Prop where
  /-- The effective record remains active. -/
  held : InputHeld baseMem tx i h sig method ptr n s.mem
  /-- The live stream includes all earlier writes. -/
  ready : WireWriter s.mem prior
  /-- The input writer's original arguments and link survive. -/
  input : WireInputSlots s.mem (TxCopy.row (TxCopy.position i n method.toUInt32))
  /-- The helper returns to its own continuation in the input writer. -/
  pc : s.pc = btcdRV64WriteTxInBufBase + site
  /-- The input stack and thread are restored. -/
  caller : s.regs 2 = wireInputSP ∧ s.regs 27 = 0x6000
  /-- The returned error has two nil words. -/
  result : s.regs 10 = 0 ∧ s.regs 11 = 0

/-- The receiver prefix after the previous hash and its little-endian index. -/
def InputHeld.outpoint (held : InputHeld baseMem tx i h sig method ptr n m) : List UInt8 :=
  SerializerInputs.bytes held.ctx.effective n ++ held.item.prevout.txid.val ++
    Codec.encode held.item.prevout.vout

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
