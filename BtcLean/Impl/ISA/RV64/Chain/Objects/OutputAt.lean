import BtcLean.Impl.ISA.RV64.Chain.Objects.ScriptAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.Steady
import BtcLean.Script.Spend.SpendContext

/-!
  # An output in the memory of Core

  Checked claims:
  * `OutputAt.frozen`: the record survives changes of writable bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {m heap : Memory} {a : Word}

/-- An output record of 40 bytes. -/
structure OutputAt (p : Permissions) (a : Word) (x : TxOut) (m : Memory) : Prop where
  /-- The record. -/
  record : Given p 8 (a, 40)
  /-- The amount. -/
  value : readLE m a 8 = x.value.toBitVec
  /-- The locking script. -/
  script : ScriptAt p (a + 8#64) x.scriptPubKey.code.val m

/-- An output survives changes of writable bytes. -/
theorem OutputAt.frozen {x : TxOut} (h : OutputAt p a x m) (keep : Frozen p m heap) :
    OutputAt p a x heap :=
  ⟨h.record, (h.record.first keep 8 (by decide)).trans h.value, h.script.frozen keep⟩

instance steadyOutput : Fact (Steady p (OutputAt p)) := ⟨OutputAt.frozen⟩

end BtcLean.Impl.ISA.RV64.Chain
