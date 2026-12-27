import BtcLean.Impl.ISA.RV64.GrowCalls
import BtcLean.Impl.ISA.RV64.Served

/-!
  # The deferred function of bytes.growSlice on RV64

  The function replaces a panic of the allocator by the panic
  bytes.ErrTooLarge. Without a panic it returns at once.

  Checked claims:
  * The function returns and changes no memory of its caller.
-/

namespace BtcLean.Impl.ISA.RV64.GrowSlice.Defer

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Kept Layout Runs from_pc)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdRV64BufferGrowSliceDeferBase

/-- The frame of the function. It has no argument. -/
abbrev layout : Layout := ⟨24, 0⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link : Word} {depth d : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- The function asks for the current panic. -/
theorem asks (b : Stage p H layout [] sp g depth I start first [] 0 s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrowSliceDefer))
    (run : Runs here (sp + word 24) g s) (back : s.regs 1 = link) :
    CheckedArrives p s fun u =>
      Stage p H layout [] sp g depth I start first [(0, 8, link)] 0 u.mem ∧
      Enters btcdRV64GoRecoverBase (here + 28) sp g u.mem u := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  desk_open code b text run 24 24 back
  rv_step text run []
  exact ⟨_, .refl, b, ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩⟩

/-- The function returns if there is no panic. -/
theorem leaves (b : Stage p H layout [] sp g depth I start first [(0, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrowSliceDefer))
    (even : link &&& ~~~1 = link) (run : Runs (here + 28) sp g s) (r10 : s.regs 10 = 0) :
    CheckedArrives p s fun u => Runs link (sp + word 24) g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r10]
  rw [ite_eq_right (by decide)]
  have ⟨saved, access⟩ := b.kept.saved (link := link) (.head _)
  rv_step text run [saved, even]
  exact ⟨access, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- Every run without a panic changes nothing. -/
theorem defer_run (enter : GoEnter p H depth 8 here btcdRV64BufferGrowSliceDefer I start s)
    (code : Linked p I start (here, btcdRV64BufferGrowSliceDefer))
    (inner : Linked p I start (btcdRV64GoRecoverBase, btcdRV64GoRecover))
    (recovers : Recovers p lib H d) (deep : 24 + d ≤ depth) :
    Served p lib (fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 2) [] 0 s.mem t.mem) s := by
  obtain ⟨sp, rfl, run, b, close⟩ := Stage.place (L := layout) (d := d) (rs := []) enter deep
    (by decide)
  refine Served.block (asks b code run rfl) fun u ⟨b, at_⟩ => ?_
  refine b.recovers recovers at_ inner le_rfl (by decide) fun t run b zero => ?_
  refine Served.block (leaves b code enter.even run zero) fun v ⟨run, same⟩ => .done ?_
  rw [← same] at b
  have ⟨back, effect⟩ := close b run
  refine ⟨back, effect.wider le_rfl fun x _ _ r mem => ?_⟩
  obtain rfl : r = (s.regs 2 + 8, 0) := by simpa using mem
  exact Nat.zero_le _

end BtcLean.Impl.ISA.RV64.GrowSlice.Defer
