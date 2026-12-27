import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.GoStage
import BtcLean.Impl.ISA.X86.GrowCalls

/-!
  # The deferred function of bytes.growSlice on x86-64

  The function replaces a panic of the allocator by the panic
  bytes.ErrTooLarge. Without a panic it returns at once.

  Checked claims:
  * The function returns and changes no memory of its caller.
-/

namespace BtcLean.Impl.ISA.X86.GrowSlice.Defer

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64BufferGrowSliceDeferBase

/-- The frame of the function. It has no argument. -/
abbrev layout : Layout := ⟨24, 0⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link : Word} {depth d : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- The function asks for the current panic. -/
theorem asks (h : Kept p H layout sp g depth I start first [(24, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrowSliceDefer)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 24) g s) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first [(24, 8, link)] 0 m ∧
      Enters btcdAMD64GoRecoverBase (here + 19) sp g m u := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 24 16 [(24, 8, link)]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩⟩

/-- The function returns if there is no panic. -/
theorem leaves (h : Kept p H layout sp g depth I start first [(24, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrowSliceDefer)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 19) sp g s) (r0 : s.regs 0 = 0) :
    CheckedArrives p s fun u => Runs link (sp + word 32) g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have ret : readLE s.mem (sp + 24#64) 8 = link := h.holds (24, 8, link) (.head _)
  refine from_pc run.pc ?_
  go_step text run [r0]
  rw [ite_eq_right (by decide)]
  go_step text run [ret]
  exact ⟨h.get user 16 8 (by decide), h.get user 24 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- Every run without a panic changes nothing. -/
theorem defer_run (enter : GoEnter p H depth 8 here btcdAMD64BufferGrowSliceDefer I start s)
    (code : Linked p I start (here, btcdAMD64BufferGrowSliceDefer))
    (inner : Linked p I start (btcdAMD64GoRecoverBase, btcdAMD64GoRecover)) (user : Canonical p)
    (recovers : Recovers p lib H d) (deep : 32 + d ≤ depth) :
    Served p lib (fun t => Back s t ∧
      GoEffect p writerAssert H (s.regs 4) [] 0 s.mem t.mem) s := by
  obtain ⟨sp, rfl, run, b, close⟩ := Stage.place (L := layout) (d := 8 + d) (rs := []) enter
    (show 24 + (8 + d) ≤ depth by omega) (by decide)
  refine Served.block (asks b.kept code user (by omega) run) fun u ⟨m, k, at_⟩ => ?_
  refine k.recovers recovers at_ inner (by omega) (by decide) fun t run k zero => ?_
  refine Served.block (leaves k code user enter.canonical run zero) fun v ⟨run, same⟩ => .done ?_
  rw [← same] at k
  have ⟨back, effect⟩ := close (b.turn k) run
  refine ⟨back, GoEffect.weaken (effect.wider le_rfl fun x _ _ r mem => ?_) (by simp)⟩
  obtain rfl : r = (s.regs 4 + 8, 0) := by simpa using mem
  exact Nat.zero_le _

end BtcLean.Impl.ISA.X86.GrowSlice.Defer
