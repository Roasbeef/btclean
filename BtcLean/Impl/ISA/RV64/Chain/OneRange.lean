import BtcLean.Impl.ISA.RV64.Chain.SinceAfter

/-!
# Steps that change one range

Checked claims:

* `one_frozen`: stores to one writable range keep the read-only memory.
* `one_since`: stores to one range in use return no block and cost nothing.
* `grant_owned`: the program may use a new block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {a : Word} {n al : Nat} {m heap : Memory}

/-- The read-only memory after changes of a writable range. -/
theorem one_frozen (h : Changes [(a, n)] m heap) (own : Owned p.readable p.writable al (a, n)) :
    Frozen p m heap := changes_frozen h (by simpa using own.write)

/-- Changes of a range in use as a step of the heap. -/
theorem one_since (h : Changes [(a, n)] m heap) (own : H.Owned m a n) :
    Since H [] [(a, n)] 0 m heap := Since.changes h (by simpa using own)

/-- The program may use a new block. -/
theorem grant_owned {S : List (Word × Nat)} (g : H.Grant S m heap n a) :
    Owned p.readable p.writable 8 (a, n) :=
  ⟨⟨by have := g.aligned; dsimp only; omega, g.fits.le,
    fun i lt => (H.usable _ _ (g.fresh i lt)).1⟩, g.fits.le,
    fun i lt => (H.usable _ _ (g.fresh i lt)).2⟩

end BtcLean.Impl.ISA.RV64.Chain
