import BtcLean.Impl.ISA.RV64.Chain.Go.Now

/-!
  # The storage that a function gets from its caller

  Checked claims:
  * `Now.reuse`: a result may lie in a range that the caller gave to the
    function.
  * `Fresh.more`: more storage can be named as reused.
  * `Now.passed`: a result of a callee is also one of the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {depth k : Nat}
  {w l n old old' : List (Word × Nat)} {m m' : Memory} {r : Word × Nat}

/-- A range that the function has from its caller, and that is still in use. -/
theorem Now.reuse (now : Now G S A sp depth w l n k m) (one : r ∈ w) (two : r ∈ l) :
    Fresh G A.mem m [r] r := fun x hit =>
  ⟨(now.able _ one x hit).1, (now.able _ one x hit).2.1, (now.held _ two x hit).live, fun _ =>
    ⟨r, .head _, hit⟩⟩

/-- A longer list of reused storage. -/
theorem Fresh.more (h : Fresh G m m' old r) (sub : old ⊆ old') : Fresh G m m' old' r :=
  fun x hit => ⟨(h x hit).1, (h x hit).2.1, (h x hit).2.2.1, fun live => by
    obtain ⟨o, mem, other⟩ := (h x hit).2.2.2 live
    exact ⟨o, sub mem, other⟩⟩

/-- A range that a callee returned stays new for the caller, whatever the caller
wrote to its own ranges before and after the call. -/
theorem Now.passed {A' : Activation} {sp' : Word} {depth' k' : Nat}
    {w' l' n' : List (Word × Nat)} {heap heap' : Memory} (was : Now G S A sp depth w l n k m)
    (now : Now G S A' sp' depth' w' l' n' k' heap) (fresh : Fresh G m' heap old r)
    (before : Changes w m m') (after : Changes w' heap heap') : Fresh G m heap' old r :=
  fun x hit => by
    obtain ⟨one, two, three, four⟩ := fresh x hit
    rw [live_same was.able before] at four
    rw [live_same now.able after]
    exact ⟨one, two, three, four⟩

end BtcLean.Impl.ISA.RV64.Go
