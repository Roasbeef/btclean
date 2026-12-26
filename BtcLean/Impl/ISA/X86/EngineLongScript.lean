import BtcLean.Impl.ISA.X86.EngineLongBox
import BtcLean.Impl.ISA.X86.EngineParseRejected

/-!
  # The x86-64 constructor refuses a long script

  The loop of NewEngine looks at the input script first, and then at the output script.

  Checked claims:
  * If the input script has more than 10,000 bytes, then NewEngine returns no engine and an error.
  * If only the output script has more than 10,000 bytes, then NewEngine parses the input script
    and returns the same error.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (errorType word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State}
  {m heap : Memory} {r rs : Nat → Word} {f fl : Flags}
  {sp fs cursor script data cap vm pair : Word} {i n : Nat} {s : State} {sig : List UInt8}

/-- NewEngine has returned a nil engine and a copy of the error for a long script. A caller that
starts the engine only without an error gets `verdict`. -/
def LongReturn (live : Word → Prop) (m : Memory) (r : Nat → Word) (sp fs : Word) (verdict : Bool)
    (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
  t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = 0 ∧ t.regs 3 = btcdAMD64ErrorITabBase ∧ t.regs 1 ≠ 0 ∧
  Mapped btcdAMD64ErrorITabBase btcdAMD64ErrorITab t.mem ∧
  DisjointRead sp 296 (t.regs 1) 24 ∧
  Spend.ErrorAt t.mem (t.regs 1) 13 0xada2fb 49 ∧ Preserved live sp 296 m t.mem ∧
  ∀ execute : Word → Bool, (if t.regs 3 = 0 then execute (t.regs 0) else false) = verdict

/-- NewEngine refuses the spend because of a long script. The runtime answers two allocations
and one request to copy the error. -/
def RejectedLong (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) (verdict : Bool) : Prop :=
  ∃ vm pair s t, ViaPair p live respond sp fs vm pair r f m s ∧ s.pc = btcdAMD64ConvTBase ∧
    Mapped btcdAMD64ConvTBase btcdAMD64ConvT s.mem ∧ s.regs 0 = errorType btcdAMD64ErrorITab ∧
    UserSpan p.readable (s.regs 3) 24 ∧ Spend.ErrorAt s.mem (s.regs 3) 13 0xada2fb 49 ∧
    respond s = some t ∧ Returns p t (LongReturn live m r sp fs verdict)

/-- After the two allocations the runtime can copy an error. -/
def LongRuntime (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) : Prop :=
  ∀ vm pair s, ViaPair p live respond sp fs vm pair r f m s → Runtime p respond live s

/-- At the header of a long script the loop ends with the error. -/
private theorem refuse (env : Setup p live sp m)
    (box : Loaded live sp m btcdAMD64ConvTBase btcdAMD64ConvT
      (UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size))
    (table : Loaded live sp m btcdAMD64ErrorITabBase btcdAMD64ErrorITab
      (UserSpan p.readable btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size))
    (runtime : LongRuntime p live respond sp fs r f m)
    (via : ViaPair p live respond sp fs vm pair r f m
      ⟨btcdAMD64NewEngineBase + 1159, rs, fl, heap, fs⟩)
    (kept : Preserved live sp 296 m heap) (saved : readLE heap (sp + 192) 8 = r 5)
    (link : readLE heap (sp + 200) 8 = readLE m (sp + 200) 8)
    (read : UserSpan p.readable cursor 24) (slice : SliceAt heap cursor data (word n) cap)
    (top : rs 4 = sp + 8) (thread : rs 14 = r 14) (lo : rs 46 = 0) (hi : rs 47 = 0)
    (ptr : rs 0 = cursor) (index : rs 3 = word i) (range : i < 2) (long : 10000 < n)
    (fits : n < 2 ^ 63) (stack : r 4 = sp + 200)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    RejectedLong p live respond sp fs r f m false := by
  have image := (env.after kept).engine
  obtain ⟨_, call, path, dest, pos, _, tg, segment, low, high, ty, src, frame, back, saved',
    address, value⟩ :=
    requestLong (f := fl) (fs := fs) image.1 image.2.1 image.2.2.2 env.write read slice top ptr
      index range long fits
  have current := kept.trans (Core.Heap.of_framed frame)
  have callee := (box.after current).1
  have slot : UserSpan p.readable sp 8 := by simpa using env.read.field 0 8 (by decide)
  have args : UserSpan p.readable (call.regs 3) 24 := by
    rw [src]
    exact env.read.field 128 24 (by decide)
  rw [← src] at value
  have whole := via.append path
  obtain ⟨⟨pc, regs, fl', out, tls⟩, response, resumes, copy⟩ :=
    runtime vm pair call whole call .refl dest callee ty args (by rw [pos]; exact slot)
      (low.trans lo) (high.trans hi)
  refine ⟨vm, pair, call, _, whole, dest, callee, ty, args, value, response, ?_⟩
  obtain ⟨ptr', rsp, _, g, seg, l, u, preserve⟩ := resumes
  dsimp only at ptr' rsp g seg l u preserve copy
  rw [pos, back] at ptr'
  rw [pos] at rsp copy
  rw [segment] at seg
  subst pc tls
  have stable := current.respond preserve
  have caller : Span live (sp + 192) 8 := by
    simpa [BitVec.add_assoc] using env.frame.field 120 8 (by decide)
  have ret : Span live (sp + 200) 8 := by
    simpa [BitVec.add_assoc] using env.frame.field 128 8 (by decide)
  have oldBP := (preserve.read caller).trans (saved'.trans saved)
  have oldRA : readLE out (sp + 200) 8 = readLE m (r 4) 8 := by
    rw [stack]
    exact (preserve.read ret).trans (address.trans link)
  obtain ⟨before, t, run, dec, step, dest, stack', bp', tg', seg', lo', hi', mem, nil, itab,
    data⟩ :=
    leaveLong (f := fl') (fs := fs) (env.after stable).engine.1 image.2.1 env.read rsp oldBP oldRA
      canonical
  refine ⟨before, t, run, dec, step, ?_⟩
  unfold LongReturn
  rw [mem, itab, data, stack, BitVec.add_assoc]
  exact ⟨by rwa [stack] at dest, stack', bp', tg'.trans (g.trans (tg.trans thread)), seg',
    lo'.trans (l.trans (low.trans lo)), hi'.trans (u.trans (high.trans hi)), nil, rfl,
    copy.1.1, (table.after stable).1, copy.2.2.1, copy.fields value, stable,
    fun _ => ite_eq_right (by decide)⟩

/-- When the loop starts with a long input script, NewEngine refuses the spend. -/
theorem AtLoopWith.first_long {model : Memory → Prop} (env : Setup p live sp m)
    (box : Loaded live sp m btcdAMD64ConvTBase btcdAMD64ConvT
      (UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size))
    (table : Loaded live sp m btcdAMD64ErrorITabBase btcdAMD64ErrorITab
      (UserSpan p.readable btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size))
    (runtime : LongRuntime p live respond sp fs r f m)
    (via : ViaPair p live respond sp fs vm pair r f m s)
    (start : AtLoopWith model p live sp fs vm pair m r script (word n) cap s)
    (long : 10000 < n) (fits : n < 2 ^ 63) (stack : r 4 = sp + 200)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    RejectedLong p live respond sp fs r f m false := by
  obtain ⟨pc, rs, fl, heap, tls⟩ := s
  obtain ⟨addr, top, -, g, seg, low, high, ptr, idx, -, alloc, -, unlock, -, -, -, saved, kept⟩ :=
    start
  dsimp only at addr top g seg low high ptr idx unlock saved kept
  subst pc tls
  have read : UserSpan p.readable pair 48 := alloc.1.2.1
  exact refuse env box table runtime via kept saved.bp saved.link
    (by simpa using read.field 0 24 (by decide)) unlock top g low high ptr (i := 0) idx (by decide)
    long fits stack canonical

/-- When the loop starts with a good input script and a long output script, NewEngine refuses the
spend. -/
theorem AtLoopWith.second_long {model : Memory → Prop} (env : Setup p live sp m)
    (box : Loaded live sp m btcdAMD64ConvTBase btcdAMD64ConvT
      (UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size))
    (table : Loaded live sp m btcdAMD64ErrorITabBase btcdAMD64ErrorITab
      (UserSpan p.readable btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size))
    (runtime : LongRuntime p live respond sp fs r f m) (image : ParserImage p live m sp (r 14))
    (free : StackClearAt true live sp) (array : ClearAt true sp pair 48)
    (via : ViaPair p live respond sp fs vm pair r f m s)
    (start : AtLoopWith model p live sp fs vm pair m r script (word sig.length) cap s)
    (first : ParseInput p live m sp (r 14) script cap sig) (few : sig.length ≤ 10000)
    (size : r 3 = word n) (long : 10000 < n) (fits : n < 2 ^ 63) (stack : r 4 = sp + 200)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    RejectedLong p live respond sp fs r f m false := by
  obtain ⟨pc, rs, fl, heap, tls⟩ := s
  obtain ⟨addr, top, rbp, g, seg, low, high, ptr, idx, -, alloc, -, unlock, lock, pairSlot, -,
    saved, kept⟩ := start
  dsimp only at addr top rbp g seg low high ptr idx unlock lock pairSlot saved kept
  subst pc tls
  have read : UserSpan p.readable pair 48 := alloc.1.2.1
  have left : ClearAt true sp pair 24 := by
    simpa using array.field (off := 0) (j := 24) (by decide)
  have right : ClearAt true sp (pair + 24) 24 := ClearAt.field array (by decide)
  obtain ⟨_, ⟨pc, cur, flags, mid, tls⟩, run, dest, rsp, -, thread, segment, l, h, -, next, inc,
    -, done⟩ :=
    first.step (i := 0) (f := fl) (fs := fs) image env kept few
      (by simpa using read.field 0 24 (by decide)) left.clear.1 unlock saved pairSlot
      top rbp g low high ptr idx (by decide)
  dsimp only at dest rsp thread segment l h next inc done
  subst pc tls
  have header := done.slice right lock
  rw [size] at header
  have spills := done.spills saved
  exact refuse env box table runtime (via.append run) (done.preserved free kept) spills.bp
    spills.link (read.field 24 24 (by decide)) header rsp thread l h next (i := 1) inc (by decide)
    long fits stack canonical

end BtcLean.Impl.ISA.X86.NewEngine
