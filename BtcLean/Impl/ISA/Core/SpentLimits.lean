import BtcLean.Transaction.TxOut

/-!
  # The sizes of the spent outputs in the concrete memory

  Checked claims:
  * The definition bounds the number of spent outputs and the size of each
    locking script.
  * `SpentLimits.total`: all scripts together have at most 327,680,000 bytes.
-/

namespace BtcLean.Impl.ISA.Core.TaprootLoader

/-- The transaction spends at most 32,768 outputs, more than a block has room
for. Each locking script has at most 10,000 bytes. No output with a longer script
can be spent. -/
structure SpentLimits (outs : List TxOut) : Prop where
  /-- The number of outputs. -/
  count : outs.length ≤ 2 ^ 15
  /-- The size of one script. -/
  each : ∀ out ∈ outs, out.scriptPubKey.code.val.length ≤ 10000

/-- The size of all scripts. -/
theorem SpentLimits.total {outs : List TxOut} (limits : SpentLimits outs) :
    (outs.map fun x => x.scriptPubKey.code.val).flatten.length ≤ 327680000 := by
  have sum : (outs.map fun x => x.scriptPubKey.code.val).flatten.length ≤
      10000 * outs.length := by
    have each := limits.each
    clear limits
    induction outs with
    | nil => exact le_rfl
    | cons x rest hyp =>
      have first := each x List.mem_cons_self
      have others := hyp fun y mem => each y (List.mem_cons_of_mem _ mem)
      rw [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      omega
  have := limits.count
  omega

end BtcLean.Impl.ISA.Core.TaprootLoader
