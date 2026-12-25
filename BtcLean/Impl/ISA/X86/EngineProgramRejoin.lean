import BtcLean.Impl.ISA.X86.EngineBuilt
import BtcLean.Impl.ISA.X86.EngineCopied
import BtcLean.Impl.ISA.X86.EngineProgramFinish
import BtcLean.Impl.ISA.X86.EngineScratchKept
import BtcLean.Impl.ISA.X86.EngineWitnessCode

/-!
  # x86-64 NewEngine after the search for a witness program

  buildWitnessProgram returns a nil error, with or without a program in the
  engine. The constructor then sets up the tokenizer, copies the transaction and
  returns. With a program it also looks up the spent output.

  Checked claims:
  * NewEngine reaches the test of the program pointer with the complete engine,
    for inputs with and without the P2SH mark.
  * From there it returns the engine and a nil error.
  * The engine holds the words that the witness helper stored.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (roots stored_framed withObject)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {respond : State → Option State} {m : Memory}
  {r : Nat → Word} {sp fs vm pair script len cap main alt : Word} {s : State} {f : Flags}
  {pk : List UInt8} {hash : Bool} {g : Option ProgramWords} {b : Word} {k : Nat}

/-- The engine before the search. -/
def opened (hash : Bool) (vm pair len : Word) (r : Nat → Word) (main alt : Word) : Memory :=
  bif hash then mark (stacksModel vm pair len r main alt) vm else stacksModel vm pair len r main alt

/-- What the return with a witness program needs from the caller: a hash cache
and a nil fetcher. -/
def FetchArguments (m : Memory) (r : Nat → Word) (sp : Word) : Prop :=
  r 10 ≠ 0 ∧ readLE m (sp + 208#64) 8 = 0

/-- With or without the P2SH mark, the constructor sets up the tokenizer and
copies the transaction. It then tests the pointer of the witness program. Two
registers hold the arguments of the output lookup. -/
theorem AtTokenizerWith.readied
    (h : AtTokenizerWith (helped g (opened hash vm pair len r main alt) vm)
      p live sp fs vm pair m r script len cap main alt s)
    (env : Setup p live sp m) (src : Transaction p live sp (r 7)) :
    CheckedArrives p s (ReadyToLook (helped g (closed hash m vm pair script len cap r main alt) vm)
      p live sp fs vm pair m r script len cap main alt) := by
  have index : readLE s.mem (vm + 152) 8 = (if len = 0 then 1 else 0) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, data⟩ := h
    rw [data.bytes.read 152 8 (by decide), read_helped (.inl (by decide)) (by decide)]
    have := (stacksModel_headers vm pair len r main alt).2.1
    cases hash
    · exact this
    · simp (disch := decide) only [opened, Bool.cond_true, mark, DisjointRead.read_field]
      exact this
  obtain ⟨low, u, run, copy⟩ := h.initialize index env
  obtain ⟨_, v, stores, ready⟩ := copy.looks env src
  refine ⟨low, v, run.trans stores, ?_⟩
  rw [finished_helped] at ready
  cases hash
  · exact ready
  · rw [opened, Bool.cond_true, completed_mark] at ready
    exact ready

/-- From this test, NewEngine returns the engine. -/
theorem ReadyWith.finishBuilt
    (h : ReadyWith (helped g (closed hash m vm pair script len cap r main alt) vm)
      p live sp fs vm pair m r script len cap main alt s)
    (env : Setup p live sp m) (stack : r 4 = sp + 200)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) (free : StackClearAt true live sp)
    (engine : Clear sp vm 440) (array : Clear sp pair 48) (image : ParserImage p live m sp (r 14))
    (ctx : ParseInput p live m sp (r 14) (r 0) (r 1) pk) (code : WitnessCode p live m sp)
    (program : ∀ w, g = some w → w.ptr ≠ 0 ∧ FetchArguments m r sp) :
    Returns p s (SuccessWith (built hash m vm pair script len cap r main alt g)
      p live sp fs vm pair m r script len cap main alt) := by
  cases g with
  | none =>
    refine h.finish ?_ env stack canonical
    have := completed_noWitness m vm pair script len cap r main alt
    cases hash
    · exact this
    · simp (disch := decide) only [helped, Option.elim_none, closed, Bool.cond_true, mark,
        DisjointRead.read_field, this]
  | some w =>
    obtain ⟨ptr, cache, fetcher⟩ := program w rfl
    have room : (readLE m (r 14 + 16) 8).toNat < sp.toNat := by
      have guard := image.room
      have low := ctx.access.layout.read.1
      have eq := congrArg BitVec.toNat (child_top sp)
      rw [BitVec.toNat_add] at eq
      change ((child sp).toNat + 232) % 2 ^ 64 = sp.toNat at eq
      omega
    refine h.finishProgram ?_ cache fetcher env free engine array code.fetch
      (witnessAccess ctx.access.layout.read env.read)
      (witnessAccess ctx.access.layout.write env.write) ctx.access.guard image.guard image.apart
      room stack canonical
    simp (disch := decide) only [helped, Option.elim_some, RV64.BuildWitness.stored,
      Scan.read_eight]
    exact ptr

/-- What the witness helper leaves for NewEngine: a nil error, and an engine with
the program, if there is one. The helper writes to the `k` stack bytes at `b`. It
keeps the other bytes that are live, and both objects. -/
def Searched (live : Word → Prop) (g : Option ProgramWords) (b : Word) (k : Nat)
    (sp vm pair : Word) (s t : State) : Prop :=
  t.pc = btcdAMD64NewEngineBase + 1707 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = s.regs 5 ∧
  t.regs 14 = s.regs 14 ∧ t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧
  t.regs 47 = s.regs 47 ∧ t.regs 0 = 0 ∧
  ∃ mid, Preserved (roots live vm pair) b k s.mem mid ∧ t.mem = helped g mid vm

/-- After the return of the witness helper, NewEngine reaches its test of the
program pointer. -/
theorem WitnessCall.resumed {n : Nat} {t : State}
    (call : WitnessCall sp fs vm r script len cap n s)
    (data : FrameData p live sp vm pair m r script len cap
      (opened hash vm pair len r main alt) s.mem)
    (back : Searched live g b k sp vm pair s t)
    (first : Allocated p (roots live vm pair) sp main (24 * 1003))
    (second : Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000))
    (env : Setup p live sp m) (src : Transaction p live sp (r 7))
    (area : Scratch live sp vm pair b k) :
    CheckedArrives p t (ReadyToLook (helped g (closed hash m vm pair script len cap r main alt) vm)
      p live sp fs vm pair m r script len cap main alt) := by
  obtain ⟨_, _, bp, thread, seg, lo, hi, _⟩ := call
  obtain ⟨_, regs, fl, heap, _⟩ := t
  obtain ⟨rfl, top, base, tg, rfl, lo', hi', nil, mid, keep, mem⟩ := back
  dsimp only at top base tg lo' hi' nil mem
  have kept := data.afterKept area env.frame keep
  have now : FrameData p live sp vm pair m r script len cap
      (helped g (opened hash vm pair len r main alt) vm) heap := by
    rw [mem]
    cases g with
    | none => exact kept
    | some w => exact kept.written (stored_framed _ _ _ _ _ _) (kept.bytes.stored _ _ _ _)
  have executable := (env.after now.kept).engine
  obtain ⟨user, t, steps, here, pos, rbp, tg', fs', low, high, recv, same⟩ :=
    resumeWitness (f := fl) (fs := s.fsBase) executable.1 executable.2.1 env.read top nil now.vmSlot
  have start : AtTokenizerWith (helped g (opened hash vm pair len r main alt) vm)
      p live sp fs vm pair m r script len cap main alt t :=
    ⟨here, pos, rbp.trans (base.trans bp), tg'.trans (tg.trans thread), fs'.trans seg,
      low.trans (lo'.trans lo), high.trans (hi'.trans hi), recv, first, second,
      by rw [same]; exact now⟩
  obtain ⟨_, out, tail, ready⟩ := start.readied env src
  exact ⟨user, out, steps.trans tail, ready⟩

/-- The same from the call of the witness helper, if the helper needs no answer of
the runtime. -/
theorem WitnessCall.readied {n : Nat} (call : WitnessCall sp fs vm r script len cap n s)
    (path : ViaStacks p live respond sp fs vm pair main alt r f m s)
    (data : FrameData p live sp vm pair m r script len cap
      (opened hash vm pair len r main alt) s.mem)
    (back : Returns p s (Searched live g b k sp vm pair s))
    (first : Allocated p (roots live vm pair) sp main (24 * 1003))
    (second : Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000))
    (env : Setup p live sp m) (src : Transaction p live sp (r 7))
    (area : Scratch live sp vm pair b k) :
    ∃ t, ViaStacks p live respond sp fs vm pair main alt r f m t ∧
      ReadyToLook (helped g (closed hash m vm pair script len cap r main alt) vm)
        p live sp fs vm pair m r script len cap main alt t := by
  obtain ⟨before, t, run, _, ret, back⟩ := back
  obtain ⟨_, out, tail, ready⟩ := call.resumed data back first second env src area
  exact ⟨out, path.append ((run.tail ret).trans tail), ready⟩

end BtcLean.Impl.ISA.X86.NewEngine
