import BtcLean.Impl.ISA.RV64.BuildWitnessImage

/-!
  # RV64 conversion of the unexpected witness error

  The conversion helper receives a readable three-word value.
  Its contract preserves both caller links and copies the supplied
  bytes. It has no witness recognition or error selection obligation.

  Checked claims:
  * A failed nested witness test on an unmarked engine reaches the
    real conversion entry with the expected descriptor.
  * After the response the helper retires its return, restoring
    both caller links and exposing the boxed error and its table.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {sp vm data ra : Word}
  {bytes : List UInt8}

open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old g cap : Word} {respond : State → Option State}
  {s t : State}

/-- The nested recognizer returns before the checked path reaches
the conversion entry with its exact link, arguments and descriptor.
The response is the only external transition. -/
def ViaBox (p : Permissions) (respond : State → Option State) (old : Word) (s t : State) : Prop :=
  ∃ cut call, s.pc = btcdRV64BuildWitnessProgramBase ∧
    ViaTest p s.mem (frame old) s.regs cut ∧ CheckedTrace p cut call ∧
    call.pc = btcdRV64ConvTBase ∧ Mapped btcdRV64ConvTBase btcdRV64ConvT call.mem ∧
    TextAccess p btcdRV64ConvTBase btcdRV64ConvT.size ∧
    call.regs 1 = btcdRV64BuildWitnessProgramBase + 454 ∧ call.regs 2 = frame old ∧
    call.regs 27 = s.regs 27 ∧ call.regs 10 = errorType btcdRV64ErrorITab ∧
    call.regs 11 = frame old + 64 ∧ Span p.readable (call.regs 11) 24 ∧
    Spend.ErrorAt call.mem (call.regs 11) 63 0x5aa906 40 ∧ respond call = some t

/-- The Go helper returns the unexpected witness error through its
link. The caller's older link remains in place. Its other live reads
outside the helper spills and original frame are preserved. -/
def Rejected (live : Word → Prop) (m : Memory) (old : Word) (s t : State) : Prop :=
  t.pc = s.regs 1 ∧ t.regs 2 = old ∧ t.regs 27 = s.regs 27 ∧
  t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 ≠ 0 ∧
  Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab t.mem ∧
  DisjointRead old 296 (t.regs 11) 24 ∧ Spend.ErrorAt t.mem (t.regs 11) 63 0x5aa906 40 ∧
  readLE t.mem old 8 = readLE s.mem old 8 ∧
  Preserved live (frame old) 153 s.mem t.mem ∧ Preserved live old 296 m t.mem

/-- A negative recognition result on an unmarked engine reaches
the conversion helper and then returns its copied value through the
checked epilogue. The runtime preserves both active links. -/
theorem reject {cut : State} (env : Setup p live old m) (image : Image p live m old)
    (free : StackClear live old) (kept : Preserved live old 296 m heap)
    (read : Span p.readable (frame old) 153) (write : Span p.writable (frame old) 153)
    (aligned : (frame old).toNat % 8 = 0)
    (marker : DataAccess p.readable (r 10 + 82) 1)
    (away : DisjointRead (frame old) 153 (r 10 + 82) 1)
    (plain : readLE heap (r 10 + 82) 1 = 0) (even : r 1 &&& ~~~1 = r 1)
    (test : ViaTest p heap (frame old) r cut)
    (runtime : Runtime p respond (protect live old) ⟨btcdRV64BuildWitnessProgramBase, r, heap⟩) :
    ∃ u, ViaBox p respond old ⟨btcdRV64BuildWitnessProgramBase, r, heap⟩ u ∧
      Returns p u (Rejected live m old ⟨btcdRV64BuildWitnessProgramBase, r, heap⟩) := by
  have current := image.after kept
  have safe := separate (free _ _ current.build.2.2.1 current.build.2.2.2)
  have jump := separate (free _ _ current.jump.2.2.1 current.jump.2.2.2)
  have reached := test.trace
  obtain ⟨pc, rs, out⟩ := cut
  have via := test
  obtain ⟨_, _, _, _, _, _, _, resume, stack, thread, no, saved⟩ := test
  dsimp only at resume stack thread no saved
  subst pc
  have build := saved.1.mapped safe current.build.1
  have code := saved.1.mapped jump current.jump.1
  obtain ⟨⟨pc, regs, mem⟩, branch, dest, top, g, same⟩ :=
    unexpected build current.build.2.1 read aligned stack no saved.2.2.2.1 marker
      ((saved.1 _ _ away).trans plain) saved.2.2.2.2
  dsimp only at dest top g same
  subst pc mem
  obtain ⟨call, path, target, back, rsp, tg, ty, src, effect, link, older, value⟩ :=
    requestBox build current.build.2.1 safe code current.jump.2.1 jump write aligned top
  have full := reached.trans (branch.trans path)
  have box := CheckedTrace.mapped full current.box.1 current.box.2.1.2
  have args : Span p.readable (call.regs 11) 24 := by
    rw [src]
    exact read.field 64 24 (by decide)
  rw [← src] at value
  obtain ⟨⟨pc, regs, result⟩, response, ⟨ret, spEq, tg', preserve⟩, copy⟩ :=
    runtime call full target box ty args
  refine ⟨_, ⟨_, call, rfl, via, branch.trans path, target, box, current.box.2.1, back, rsp,
    tg.trans (g.trans thread), ty, src, args, value, response⟩, ?_⟩
  dsimp only at ret spEq tg' preserve copy
  rw [back] at ret
  subst pc
  rw [rsp] at spEq copy
  have liveLink : Span (protect live old) (frame old) 8 :=
    ⟨by have := read.1; omega, fun i hi => .inr ⟨i, hi, rfl⟩⟩
  have savedLink := (preserve.read liveLink).trans (link.trans saved.2.1)
  have both : Preserved live (frame old) 153 heap result :=
    ((Core.Heap.of_framed saved.1).trans (Core.Heap.of_framed effect)).respond
      (kept_before preserve)
  have stable : Preserved live old 296 m result := by
    intro a j span gap
    exact (both _ _ span (separate (free _ _ span gap))).trans (kept _ _ span gap)
  have slot : DataAccess p.readable (frame old) 8 :=
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩
  obtain ⟨before, t, run, dec, step, dest, stack, g', mem, tab, obj⟩ :=
    leave (image.after stable).build.1 current.build.2.1 spEq savedLink even slot
  refine ⟨before, t, run, dec, step, ?_⟩
  unfold Rejected
  rw [mem, obj]
  refine ⟨dest, stack.trans (caller old), g'.trans (tg'.trans (tg.trans (g.trans thread))),
    tab, copy.1.1, (image.after stable).table.1, boxOutside env.frame copy, copy.fields value,
    ?_, both, stable⟩
  have oldLink := older.trans saved.2.2.1
  rw [caller] at oldLink
  exact ((kept_before preserve).read env.frame.1).trans oldLink

end BtcLean.Impl.ISA.RV64.BuildWitness
