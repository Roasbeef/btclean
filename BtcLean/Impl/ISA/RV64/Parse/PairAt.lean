import BtcLean.Impl.ISA.RV64.Parse.Parsed

/-!
  # The stream argument of the readers on RV64

  The readers of transactions get a pair: a reference to the parameters and a
  reference to the stream.

  Checked claims:
  * `PairAt.since`: the pair survives every step that leaves it alone.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Chain Wide

/-- The pair at `q` leads to the stream at `a`. -/
structure PairAt (p : Permissions) (H : Heap (Data p)) (q a : Word) (m : Memory) : Prop where
  /-- The pair can be read. -/
  shown : Shown p.readable 8 (q, 16)
  /-- It is in use. -/
  taken : H.Owned m q 16
  /-- Its second part. -/
  target : readLE m (q + 8#64) 8 = a

variable {p : Permissions} {H : Heap (Data p)} {m heap : Memory} {q a : Word} {c : Nat}
  {S : List (Word × Nat)}

/-- The pair survives a step that leaves it alone. -/
theorem PairAt.since (h : PairAt p H q a m) (step : Since H [] S c m heap)
    (gap : ∀ r ∈ S, Apart r (q, 16)) : PairAt p H q a heap := by
  have ⟨shown, taken, target⟩ := h
  have copy := step.copy taken gap
  exact ⟨shown, step.owned taken, by rv_fact⟩

end BtcLean.Impl.ISA.RV64.Parse
