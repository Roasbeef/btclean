import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptCheckSite

/-!
# The memory before the first script check

The loop over the inputs does not change the facts that the hashes and the list of the spent
outputs give. This structure collects them for the memory at the entry of the loop.

Checked claims:

* `ScriptRun` states the facts.
* `ScriptRun.ready_after`: the data object stays ready during the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The parts of the memory that the loop over the inputs may change. -/
abbrev runRanges {p : Permissions} {H : Heap (Data p)} (K : ScriptCaches p H) (r : Nat → Word) :
    List (Word × Nat) :=
  scriptStack r :: K.ranges

/-- The facts about the memory `entry` at the entry of the loop. The function started with the
memory `m`. The vector of the spent outputs is at `b`. -/
structure ScriptRun (p : Permissions) (H : Heap (Data p)) (K : ScriptCaches p H)
    (r : Nat → Word) (tx : Tx) (coins : List Coin) (b : Word) (outs : List (List UInt8 × Word))
    (m entry : Memory) : Prop where
  /-- The read-only memory. -/
  same : Frozen p m entry
  /-- There is one coin for each input. -/
  count : coins.length = tx.body.inputs.val.length
  /-- The data object is ready. -/
  ready : HashedData p H (r 16) tx coins b outs entry
  /-- The caches are in a valid state. -/
  caches : K.holds entry
  /-- The stack, the data object and the caches are in use. -/
  taken : ∀ q ∈ (r 16, 296) :: runRanges K r, H.Owned entry q.1 q.2
  /-- The vector and the scripts are apart from them. -/
  apart : ∀ g ∈ outputRanges b outs, ∀ q ∈ (r 16, 296) :: runRanges K r, Apart q g
  /-- The data object is apart from the parts that the loop changes. -/
  data : ∀ q ∈ runRanges K r, Apart q (r 16, 296)

/-- The data object stays ready while the changes stay in the parts of the loop. -/
theorem ScriptRun.ready_after {p : Permissions} {H : Heap (Data p)} {K : ScriptCaches p H}
    {r : Nat → Word} {tx : Tx} {coins : List Coin} {b : Word} {outs : List (List UInt8 × Word)}
    {c : Nat} {m entry heap : Memory} (run : ScriptRun p H K r tx coins b outs m entry)
    (since : Since H [] (runRanges K r) c entry heap) :
    HashedData p H (r 16) tx coins b outs heap := by
  have dataTaken : H.Owned entry (r 16) 296 := run.taken _ List.mem_cons_self
  have length : outs.length = coins.length := by
    simpa using congrArg List.length run.ready.scripts
  have vectorTaken : H.Owned entry b (40 * coins.length) :=
    length ▸ Heap.block_owned run.ready.spent.live
  have clear : ∀ g ∈ outputRanges b outs, ∀ q ∈ runRanges K r, Apart q g :=
    fun g mem q inside => run.apart g mem q (.tail _ inside)
  refine run.ready.copied (since.copy dataTaken run.data) ?_
    (since.copy vectorTaken fun q inside => ?_)
  · exact run.ready.spent.through
      (since.through (F := []) (R := H.room) (by simp) (by simp) since.room)
      (fun g mem q inside => clear g mem q (by simpa using inside))
  · rw [← length]
    exact clear _ List.mem_cons_self q inside

end BtcLean.Impl.ISA.RV64.Chain
