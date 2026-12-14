import BtcLean.Impl.ISA.X86.EnginePushDecline

/-!
  # Boxing the constructor's non-push error on x86-64

  The scanner's local error, if any, stays in its frame. NewEngine
  always builds its own error with number 48 and calls convT once
  after a false scanner return.

  Checked claims:
  * The conversion helper receives the local descriptor and a
    readable return link to offset 775.
  * The constructor returns the allocated copy through the
    original link and the caller skips Execute.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (errorType)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

/-- The checked path to the final conversion call includes the
actual error, its readable source, and the link pushed by CALL. -/
def ViaPushBox (p : Permissions) (respond : State → Option State)
    (sp : Word) (start stop : State) : Prop :=
  ∃ s, CheckedTrace p start s ∧ s.pc = btcdAMD64ConvTBase ∧
    Mapped btcdAMD64ConvTBase btcdAMD64ConvT s.mem ∧
    s.regs 4 = sp ∧ UserSpan p.readable sp 8 ∧ readLE s.mem sp 8 = btcdAMD64NewEngineBase + 775 ∧
    s.regs 0 = errorType btcdAMD64ErrorITab ∧ s.regs 3 = sp + 128 ∧
    UserSpan p.readable (s.regs 3) 24 ∧ Spend.ErrorAt s.mem (s.regs 3) 48 0xacd1ab 35 ∧
    respond s = some stop

/-- The constructor has returned a nil engine, the linked error table
and an allocated copy of the non-push descriptor. The caller's live
reads survive and every Execute continuation is skipped. -/
def PushRejected (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (sp fs : Word) (verdict : Bool) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
  t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = 0 ∧ t.regs 3 = btcdAMD64ErrorITabBase ∧ t.regs 1 ≠ 0 ∧
  Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab t.mem ∧
  DisjointRead sp 296 (t.regs 1) 24 ∧
  Spend.ErrorAt t.mem (t.regs 1) 48 0xacd1ab 35 ∧ Preserved live sp 296 m t.mem ∧
  ∀ execute : Word → Bool, (if t.regs 3 = 0 then execute (t.regs 0) else false) = verdict

variable {p : Permissions} {live protect : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp fs : Word} {s : State}

/-- After a false push-only result, one successful conversion
returns a nil engine and the non-push error to the caller. -/
theorem Declined.reject (declined : Declined live m sp fs r s)
    (env : Setup p live sp m) (err : PushErrorImage p live protect m sp)
    (stack : r 4 = sp + 200) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (runtime : Runtime p respond live s) :
    ∃ u, ViaPushBox p respond sp s u ∧ Returns p u (PushRejected live m r sp fs false) := by
  obtain ⟨pc, rs, flags, heap, tls⟩ := s
  obtain ⟨addr, top, _, tg, seg, lo, hi, no, bp, link, kept⟩ := declined
  dsimp only at addr top tg seg lo hi no bp link kept
  subst pc tls
  have image := (env.after kept).engine
  obtain ⟨_, call, path, dest, pos, _, thread, segment, low, high, ty, src, frame,
    back, saved, address, value⟩ :=
    requestPushError (f := flags) (fs := fs) image.1 image.2.1 image.2.2.2 env.write top no
  have current := kept.trans (Core.Heap.of_framed frame)
  have box := current.mapped err.box.1 err.box.2 err.support.layout.box.1
  have slot : UserSpan p.readable sp 8 := by simpa using env.read.field 0 8 (by decide)
  have args : UserSpan p.readable (call.regs 3) 24 := by
    rw [src]
    exact env.read.field 128 24 (by decide)
  rw [← src] at value
  obtain ⟨⟨pc, regs, fl, out, tls⟩, response, resumes, copy⟩ :=
    runtime call path dest box ty args (by rw [pos]; exact slot) (low.trans lo) (high.trans hi)
  refine ⟨_, ⟨call, path, dest, box, pos, slot, back, ty, src, args, value, response⟩, ?_⟩
  obtain ⟨ptr, rsp, _, g, seg, l, u, preserve⟩ := resumes
  dsimp only at ptr rsp g seg l u preserve copy
  rw [pos, back] at ptr
  rw [pos] at rsp copy
  rw [segment] at seg
  subst pc tls
  have stable := current.respond preserve
  have caller : Span live (sp + 192) 8 := by
    simpa [BitVec.add_assoc] using env.frame.field 120 8 (by decide)
  have ret : Span live (sp + 200) 8 := by
    simpa [BitVec.add_assoc] using env.frame.field 128 8 (by decide)
  have oldBP := (preserve.read caller).trans (saved.trans bp)
  have oldRA : readLE out (sp + 200) 8 = readLE m (r 4) 8 := by
    rw [stack]
    exact (preserve.read ret).trans (address.trans link)
  obtain ⟨before, t, run, dec, step, dest, stack', bp', tg', seg', lo', hi', mem,
    nil, itab, data⟩ :=
    leavePushError (f := fl) (fs := fs) (env.after stable).engine.1 image.2.1 env.read
      rsp oldBP oldRA canonical
  refine ⟨before, t, run, dec, step, ?_⟩
  unfold PushRejected
  rw [mem, itab, data, stack, BitVec.add_assoc]
  exact ⟨by rwa [stack] at dest, stack', bp', tg'.trans (g.trans (thread.trans tg)), seg',
    lo'.trans (l.trans (low.trans lo)), hi'.trans (u.trans (high.trans hi)), nil, rfl,
    copy.1.1, (err.table.after stable).1, copy.2.2.1, copy.fields value, stable,
    fun _ => ite_eq_right (by decide)⟩

end BtcLean.Impl.ISA.X86.NewEngine
