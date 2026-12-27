import BtcLean.Impl.ISA.RV64.Chain.Objects.InputAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.ItemAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.OutputAt
import BtcLean.Transaction.Txid

/-!
  # A transaction in the memory of Core

  The object holds the two hashes that its constructor computed.

  Checked claims:
  * `TxAt.frozen`: the transaction survives changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {m heap : Memory} {a : Word}

/-- The witness stacks of a transaction, one for each input. -/
def witnessStacks (tx : Tx) : List (List (List UInt8)) :=
  (List.range tx.body.inputs.val.length).map tx.inputWitness

/-- A transaction object of 128 bytes. It stores the two hashes that its
constructor computed. -/
structure TxAt (p : Permissions) (a : Word) (tx : Tx) (m : Memory) : Prop where
  /-- The object. -/
  object : Given p 8 (a, 128)
  /-- The inputs. -/
  inputs : VectorAt p (InputAt p) 104 a tx.body.inputs.val m
  /-- The witness stacks inside the input records. -/
  witness : Rows p (StackAt p) 104 (readLE m a 8 + 80#64) (witnessStacks tx) m
  /-- The outputs. -/
  outputs : VectorAt p (OutputAt p) 40 (a + 24#64) tx.body.outputs.val m
  /-- The version. -/
  version : readLE m (a + 48#64) 4 = tx.body.version.toBitVec.setWidth 64
  /-- The lock time. -/
  lockTime : readLE m (a + 52#64) 4 = tx.body.lockTime.toBitVec.setWidth 64
  /-- The flag for witness data. -/
  segwit : readLE m (a + 56#64) 1 = if tx.isSegWit then 1#64 else 0#64
  /-- The hash without witness data. -/
  txid : Spells (a + 57#64) tx.txid.bytes m
  /-- The hash with witness data. -/
  wtxid : Spells (a + 89#64) tx.wtxid.bytes m

/-- A transaction survives changes of writable bytes. -/
theorem TxAt.frozen {tx : Tx} (h : TxAt p a tx m) (keep : Frozen p m heap) :
    TxAt p a tx heap := by
  have field (o k : Nat) (fit : o + k ≤ 128) := h.object.field keep o k fit
  refine ⟨h.object, h.inputs.frozen keep, ?_, h.outputs.frozen keep,
    (field 48 4 (by decide)).trans h.version, (field 52 4 (by decide)).trans h.lockTime,
    (field 56 1 (by decide)).trans h.segwit, ?_, ?_⟩
  · rw [h.object.first keep 8 (by decide)]
    exact h.witness.frozen keep
  · exact h.object.spells keep 57 (by rw [Hash256.bytes, Hash256.length_val]; decide) h.txid
  · exact h.object.spells keep 89 (by rw [Hash256.bytes, Hash256.length_val]; decide) h.wtxid

instance steadyTx : Fact (Steady p (TxAt p)) := ⟨TxAt.frozen⟩

end BtcLean.Impl.ISA.RV64.Chain
