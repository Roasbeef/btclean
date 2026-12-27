import BtcLean.Impl.ISA.X86.Chain.Go.Returned
import BtcLean.Impl.ISA.RV64.Chain.Go.Reuse

/-!
  # Ranges that a call leaves in use

  Checked claims:
  * `Returned.stay`: a range that the caller owned before a call is still in use after it.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Fresh Given Held)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {ws zs : List (Word × Nat)}
  {cost : Nat} {out : (Nat → Word) → Memory → Prop} {t : State} {pc sp : Word}
  {g : Flags} {fs : Word}

/-- The ranges `zs` of the caller are still in use after the call. -/
theorem Returned.stay (h : Returned G ⟨pc, r, g, m, fs⟩ ws cost out t)
    (able : ∀ s ∈ zs, Able G.base S s)
    (held : ∀ s ∈ zs, Held G.base sp m s) : ∀ s ∈ zs, Fresh G.base m t.mem zs s :=
  fun s mem x hit =>
  ⟨(able s mem x hit).1, (able s mem x hit).2.1, h.live x (held s mem x hit).live,
    fun _ => ⟨s, mem, hit⟩⟩

end BtcLean.Impl.ISA.X86.Go
