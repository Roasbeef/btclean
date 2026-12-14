import BtcLean.Impl.ISA.RV64.EnginePushDecline

/-!
  # Boxing the constructor's non-push error on RV64

  The scanner's local error, if any, stays in its frame. NewEngine
  always builds its own error with number 48 and calls convT once
  after a false scanner return.

  Checked claims:
  * The conversion helper receives the local descriptor and a
    link back to offset 644.
  * The constructor returns the allocated copy through the
    original link and the caller skips Execute.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (errorType)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

/-- The constructor calls the linked conversion helper with a
readable copy of the error and the link back to its epilogue. -/
def ViaPushBox (p : Permissions) (respond : State → Option State)
    (sp : Word) (start stop : State) : Prop :=
  ∃ s, CheckedTrace p start s ∧ s.pc = btcdRV64ConvTBase ∧
    Mapped btcdRV64ConvTBase btcdRV64ConvT s.mem ∧
    s.regs 2 = sp ∧ s.regs 1 = btcdRV64NewEngineBase + 644 ∧
    s.regs 10 = errorType btcdRV64ErrorITab ∧ s.regs 11 = sp + 136 ∧
    Span p.readable (s.regs 11) 24 ∧ Spend.ErrorAt s.mem (s.regs 11) 48 0x5a5912 35 ∧
    respond s = some stop

/-- The nil engine and the nonzero error table skip any Execute
continuation. The copied non-push descriptor and live reads survive. -/
def PushRejected (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (sp : Word) (verdict : Bool) (t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
  t.regs 10 = 0 ∧ t.regs 11 = btcdRV64ErrorITabBase ∧ t.regs 12 ≠ 0 ∧
  Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab t.mem ∧
  DisjointRead sp 296 (t.regs 12) 24 ∧
  Spend.ErrorAt t.mem (t.regs 12) 48 0x5a5912 35 ∧ Preserved live sp 296 m t.mem ∧
  ∀ execute : Word → Bool, (if t.regs 11 = 0 then execute (t.regs 10) else false) = verdict

variable {p : Permissions} {live protect : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp data : Word} {len : Nat} {s : State}

/-- A final conversion of the non-push error leads to a nil
engine and a checked return to the constructor's original caller. -/
theorem Declined.reject (declined : Declined live m sp r s)
    (env : Setup p live sp m) (err : PushErrorImage p live protect m sp data len)
    (stack : r 2 = sp + 200) (even : r 1 &&& ~~~1 = r 1)
    (runtime : Runtime p respond live s) :
    ∃ u, ViaPushBox p respond sp s u ∧ Returns p u (PushRejected live m r sp false) := by
  obtain ⟨pc, rs, heap⟩ := s
  obtain ⟨addr, top, tg, no, link, kept⟩ := declined
  dsimp only at addr top tg no link kept
  subst pc
  have image := (env.after kept).engine
  have jump := err.toBox.after kept
  obtain ⟨call, path, dest, back, pos, thread, ty, src, frame, saved, value⟩ :=
    requestPushError image.1 image.2.1 image.2.2.2 jump.1 jump.2.1 jump.2.2.2 env.write
      env.aligned top no
  have current := kept.trans (Core.Heap.of_framed frame)
  have box := current.mapped err.box.1 err.box.2 err.support.layout.box.1
  have args : Span p.readable (call.regs 11) 24 := by
    rw [src]
    exact env.read.field 136 24 (by decide)
  rw [← src] at value
  obtain ⟨⟨pc, regs, out⟩, response, ⟨ptr, rsp, g, preserve⟩, copy⟩ :=
    runtime call path dest box ty args
  refine ⟨_, ⟨call, path, dest, box, pos, back, ty, src, args, value, response⟩, ?_⟩
  dsimp only at ptr rsp g preserve copy
  rw [back] at ptr
  subst pc
  rw [pos] at rsp copy
  have stable := current.respond preserve
  have old : readLE out sp 8 = r 1 := (preserve.read env.frame.1).trans (saved.trans link)
  have slot : DataAccess p.readable sp 8 :=
    ⟨env.aligned, by simpa using env.read.field 0 8 (by decide)⟩
  obtain ⟨before, t, run, dec, step, dest, top', tg', mem, nil, tab, obj⟩ :=
    leavePushError (env.after stable).engine.1 image.2.1 rsp old even slot
  refine ⟨before, t, run, dec, step, ?_⟩
  unfold PushRejected
  rw [mem, obj, tab]
  refine ⟨dest, top'.trans stack.symm, tg'.trans (g.trans (thread.trans tg)), nil, rfl,
    copy.1.1, (err.table.after stable).1, copy.2.2.1, copy.fields value, stable, ?_⟩
  intro execute
  exact ite_eq_right (by decide)

end BtcLean.Impl.ISA.RV64.NewEngine
