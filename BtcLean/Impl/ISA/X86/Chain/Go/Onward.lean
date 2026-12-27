import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.X86.Chain.Go.Returned

/-!
  # The rest of a run on x86-64

  A loop is proved from a state in the middle of a function. The return from this
  state is a return of the whole function.

  Checked claims:
  * `leave_onward`: a return from the rest of a run is a return of the whole run.
  * `Returned.still`: a function has not changed its inputs.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now World Able)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {sp pc fs : Word} {depth k cost : Nat}
  {rs w l n w' : List (Word × Nat)} {m m₀ : Memory} {r : Nat → Word} {f : Flags}
  {out out' : (Nat → Word) → Memory → Prop} {t : State}

/-- The rest of a run ends the whole run. The return address is still the same. -/
theorem leave_onward (h : Now G.base S ⟨r 4, rs, cost, m₀⟩ sp depth w l n k m)
    (sub : Covered w' w) (link : readLE m (r 4) 8 = readLE m₀ (r 4) 8)
    (back : Returned G ⟨pc, r, f, m, fs⟩ w' k out t)
    (result : out t.regs t.mem → out' t.regs t.mem) :
    Returned G ⟨pc, r, f, m₀, fs⟩ rs cost out' t where
  at_ := back.at_.trans link
  top := back.top
  same := back.same
  forward := back.forward
  tls := back.tls
  live x use := back.live x (h.live x use)
  room := by
    have : G.heap.room m₀ + k ≤ G.heap.room m + cost := h.room
    have := back.room
    dsimp only at *
    omega
  tidy := back.tidy
  kept x safe off := by
    refine (back.kept x ⟨h.live x safe.live, safe.user, safe.high⟩
      (outside_iff.mpr fun s mem hit => ?_)).trans (h.kept x safe off)
    obtain ⟨q, one, part⟩ := sub s mem
    exact h.mine q one x (part x hit) safe off
  out := result back.out

/-- A function has not changed the inputs that it relied on. -/
theorem Returned.still (back : Returned G ⟨pc, r, f, m, fs⟩ rs cost out t)
    (world : World G.base S m) (high : (r 4).toNat ≤ G.top) (able : ∀ s ∈ rs, Able G.base S s) :
    Still S.I m t.mem := fun x own =>
  back.kept x ⟨world.live x own, world.plain x own, (world.off x own).imp_right high.trans⟩
    (outside_iff.mpr fun s mem hit => (able s mem x hit).2.2 own)

end BtcLean.Impl.ISA.X86.Go
