import BtcLean.Impl.ISA.X86.Chain.Go.Returned

/-!
  # Returns with weaker results on x86-64

  Checked claims:
  * `Returned.imp`: a function that returns with a result also returns with every
    weaker one.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- A return with a weaker result. -/
theorem Returned.imp {G : Program} {s t : State} {rs : List (Word × Nat)} {cost : Nat}
    {out out' : (Nat → Word) → Memory → Prop} (h : Returned G s rs cost out t)
    (next : ∀ q heap, out q heap → out' q heap) : Returned G s rs cost out' t :=
  { h with out := next _ _ h.out }

end BtcLean.Impl.ISA.X86.Go
