import BtcLean.Impl.ISA.RV64.Chain.ByteVector
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyState

/-!
# The local variables of `ConnectBlock` before its loop

Checked claims:

* `EarlyFrame.copied`: the variables survive a step that keeps these parts of the stack.
* `EarlyFrame.changes`: they survive stores to other places.
* `EarlyFrame.after`: they survive a step before the loop that changes other parts of the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {S F F' G T : List (Word × Nat)} {coins : UtxoSet} {spent k : Nat}
  {r : Nat → Word} {cell c : Word} {x : Hash256} {m mid heap : Memory}

/-- The hash `x` of the block, the pointer to it, the parameters of the network, and the result of
`CheckBlock`, which is true. -/
structure EarlyFrame (r : Nat → Word) (c : Word) (x : Hash256) (heap : Memory) : Prop where
  /-- The hash. -/
  hash : Spells (r 2 - 2104#64) x.bytes heap
  /-- The pointer to the hash. -/
  place : readLE heap (r 2 - 3008#64) 8 = r 2 - 2104#64
  /-- The parameters of the network. -/
  params : readLE heap (r 2 - 3024#64) 8 = c
  /-- The result. -/
  result : readLE heap (r 2 - 3080#64) 8 = 1#64

/-- The ranges of the variables. -/
def earlyFrame (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 2104#64, 32), (r 2 - 3008#64, 8), (r 2 - 3024#64, 8), (r 2 - 3080#64, 8)]

/-- The variables survive a step that keeps these parts of the stack. -/
theorem EarlyFrame.copied (h : EarlyFrame r c x mid)
    (same : ∀ q ∈ earlyFrame r, Copy mid heap q.1 q.1 q.2) : EarlyFrame r c x heap := by
  simp only [earlyFrame, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at same
  obtain ⟨one, two, three, four⟩ := same
  exact ⟨h.hash.copied (by rwa [Hash256.bytes, Hash256.length_val]),
    by rw [read_copied two, h.place], by rw [read_copied three, h.params],
    by rw [read_copied four, h.result]⟩

/-- The variables survive stores to other places. -/
theorem EarlyFrame.changes (h : EarlyFrame r c x mid) (stores : Changes T mid heap)
    (parts : ∀ t ∈ T, ∀ q ∈ earlyFrame r, Apart t q) : EarlyFrame r c x heap :=
  h.copied fun q mem => changes_copy stores fun t inside => parts t inside q mem

/-- The variables survive a step before the loop that changes other parts of the stack. -/
theorem EarlyFrame.after (h : EarlyFrame r c x mid)
    (old : EarlyState V lib cell r K S F m coins spent F' G mid)
    (step : Through H (V.room (r 14)) F' T k mid heap)
    (parts : ∀ t ∈ T, (∀ q ∈ earlyFrame r, Apart t q) ∨ ∃ s ∈ S, Part t s) :
    EarlyFrame r c x heap :=
  h.copied fun q mem => old.copy step (by
    revert q
    unfold earlyFrame
    rv_each ⟨by region, by region, by region, by region⟩) fun t inside =>
      (parts t inside).imp_left fun all => all q mem

end BtcLean.Impl.ISA.RV64.Chain
