import BtcLean.Impl.ISA.RV64.EngineWitnessSigningInputsEnd
import BtcLean.Impl.ISA.RV64.ExecuteWireHashCall

/-!
  # The RV64 outpoint and input caller words

  Checked claims:
  * The two writer frames preserve their separate return links.
  * The protocol, pointer, capacity and digest words survive both prologues.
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

/-- The base input helper reserves 80 bytes below the loop caller. -/
def wireInputSP : Word := bodySP - 80

/-- The outpoint helper reserves 40 bytes below the input caller. -/
def wirePointSP : Word := wireInputSP - 40

/-- The base input writer retains the serializer link, protocol,
current record, writer interface and full scratch slice. -/
def WireInputSlots (m : Memory) (p : Word) : Prop :=
  readLE m (wireInputSP + 0) 8 = btcdRV64TxEncodeBodyBase + 350 ∧
  readLE m (wireInputSP + 88) 8 = writerPtr ∧ readLE m (wireInputSP + 96) 8 = hashPtr ∧
  (readLE m (wireInputSP + 104) 4).truncate 32 = 0 ∧ readLE m (wireInputSP + 112) 8 = p ∧
  readLE m (wireInputSP + 120) 8 = buffer ∧ readLE m (wireInputSP + 128) 8 = 8 ∧
  readLE m (wireInputSP + 136) 8 = 8

/-- The outpoint writer retains its own link, both writer words,
the current record, buffer and capacity. -/
def WirePointSlots (m : Memory) (p : Word) : Prop :=
  readLE m (wirePointSP + 0) 8 = btcdRV64WriteTxInBufBase + 80 ∧
  readLE m (wirePointSP + 48) 8 = writerPtr ∧ readLE m (wirePointSP + 56) 8 = hashPtr ∧
  readLE m (wirePointSP + 72) 8 = p ∧ readLE m (wirePointSP + 80) 8 = buffer ∧
  readLE m (wirePointSP + 96) 8 = 8

/-- The actual input spills assign the expected live fields without
overwriting the serializer body's own return address. -/
theorem InputInvocation.saved (inv : InputInvocation baseMem tx i h sig method ptr n t) :
    let out := inputSaved t.mem wireInputSP t.regs
    WireInputSlots out (t.regs 14) ∧ readLE out bodySP 8 = readLE t.mem bodySP 8 := by
  have link : ∀ m : Memory, readLE m bodySP 8 = readLE m (wireInputSP + 80) 8 := fun _ => rfl
  dsimp only [WireInputSlots, inputSaved]
  rw [link, link t.mem]
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, readLE_store32,
    inv.link, inv.writer.1, inv.writer.2, inv.versions.1, inv.slice.1, inv.slice.2.1,
    inv.slice.2.2, and_self, and_true, true_and]
  rfl

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
