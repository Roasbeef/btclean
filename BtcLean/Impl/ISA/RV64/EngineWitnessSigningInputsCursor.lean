import BtcLean.Impl.ISA.RV64.EngineWitnessSigningInputsLocal
import BtcLean.Impl.ISA.Spend.TxCopyIndexed
import BtcLean.Impl.ISA.Spend.SerializerInputs

/-!
  # The RV64 cursor into the effective signing inputs

  Checked claims:
  * The saved pointer and count describe the edited vector at every cursor.
  * Each active slot and all five fields address the exact effective input.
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

/-- The working transaction identified by the serializer and the selected program. -/
def WireBody.effective (ctx : WireBody baseMem tx i h sig method ptr m) : TxBody :=
  LegacySigning.modified tx.body i (LegacyInputs.keyHashScript h sig ctx.size) method.toUInt32

/-- The effective vector has exactly the length used by the input counter. -/
theorem WireBody.length (ctx : WireBody baseMem tx i h sig method ptr m) :
    ctx.effective.inputs.val.length = inputCount tx.body method :=
  (inputCount_eq ctx.data.valid (LegacyInputs.keyHashScript h sig ctx.size)).symm

/-- An active slot of the current transaction points to the copied row
whose measured fields supply this position of the edited vector. -/
theorem WireBody.indexed (ctx : WireBody baseMem tx i h sig method ptr m)
    (active : n < ctx.effective.inputs.val.length) :
    TxCopy.Indexed m (signingSP + 80) i n tx.body.inputs.val.length ptr
      (LegacyInputs.keyHashScript h sig ctx.size) method.toUInt32 ctx.effective.inputs.val[n] :=
  ctx.data.data.1.indexed ctx.data.valid ctx.data.fields.inputs ctx.data.program active

/-- The live serializer body, writer prefix and loop registers at the signed test. -/
structure InputCursor (baseMem : Memory) (tx : Tx) (i : Nat) (h sig : List UInt8) (method : UInt8)
    (ptr : Word) (n : Nat) (t : State) : Prop where
  /-- The upper caller and every edited field are still available. -/
  ctx : WireBody baseMem tx i h sig method ptr t.mem
  /-- The live receiver contains the version, count and first n inputs. -/
  ready : WireWriter t.mem (SerializerInputs.bytes ctx.effective n)
  /-- The next instruction checks the signed count before dereferencing. -/
  pc : t.pc = btcdRV64TxEncodeBodyBase + 316
  /-- Both stack and goroutine registers retain the current caller. -/
  caller : t.regs 2 = bodySP ∧ t.regs 27 = 0x6000
  /-- The transaction argument has been loaded from the earlier call. -/
  source : t.regs 5 = signingSP + 72
  /-- The slot pointer is relative to the actual effective slice base. -/
  slot : t.regs 6 = readLE t.mem (signingSP + 80) 8 + word (8 * n)
  /-- The comparison uses the measured effective length. -/
  count : t.regs 7 = word (inputCount tx.body method)
  /-- The length survives in the body frame between calls. -/
  saved : readLE t.mem (bodySP + 88) 8 = word (inputCount tx.body method)
  /-- The current input index equals the number of transmitted records. -/
  index : t.regs 8 = word n

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
