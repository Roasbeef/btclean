import BtcLean.Impl.ISA.RV64.Chain.Objects.ScriptAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.Steady
import BtcLean.Script.Spend.SpendContext

/-!
  # An input in the memory of Core

  Checked claims:
  * `InputAt.frozen`: the record survives changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {m heap : Memory} {a : Word}

/-- An input record of 104 bytes. The witness stack at offset 80 has its own
predicate. -/
structure InputAt (p : Permissions) (a : Word) (x : TxIn) (m : Memory) : Prop where
  /-- The record. -/
  record : Given p 8 (a, 104)
  /-- The hash of the spent transaction. -/
  txid : Spells a x.prevout.txid.bytes m
  /-- The number of the spent output. -/
  vout : readLE m (a + 32#64) 4 = x.prevout.vout.toBitVec.setWidth 64
  /-- The unlocking script. -/
  script : ScriptAt p (a + 40#64) x.scriptSig.code.val m
  /-- The sequence number. -/
  sequence : readLE m (a + 72#64) 4 = x.sequence.toBitVec.setWidth 64

/-- An input survives changes of writable bytes. -/
theorem InputAt.frozen {x : TxIn} (h : InputAt p a x m) (keep : Frozen p m heap) :
    InputAt p a x heap := by
  refine ⟨h.record, fun i lt => ?_, ?_, h.script.frozen keep, ?_⟩
  · have := x.prevout.txid.length_val
    exact (h.record.byte keep (by rw [Hash256.bytes, this] at lt; omega)).trans (h.txid i lt)
  · exact (h.record.field keep 32 4 (by decide)).trans h.vout
  · exact (h.record.field keep 72 4 (by decide)).trans h.sequence

instance steadyInput : Fact (Steady p (InputAt p)) := ⟨InputAt.frozen⟩

end BtcLean.Impl.ISA.RV64.Chain
