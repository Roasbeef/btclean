import BtcLean.Impl.ISA.X86.ExecuteSwitchReset

/-!
  # The first linked Step return with a fresh locking script

  Checked claims:
  * Switching scripts leaves the engine and stack bytes outside the
    modified fields intact, including the suspended loop links.
  * Step returns false and nil. The ensuing CALL reenters Step at the
    same receiver and stack depth.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed Fresh)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word} {f : Flags}
  {sp vm pair fs data len cap : Word} {s t u : State}


open RV64.Execute (Plain)

variable {bp ra g : Word} {bytes : List UInt8}

/-- The new receiver contains the copied locking slice and cursor. -/
def lockReceiver (m : Memory) (sp vm data len cap : Word) : Memory :=
  lockCopy (lockTemp m sp vm data len cap) sp vm

/-- The next Step begins with its link renewed by the loop CALL. -/
def switched (m : Memory) (sp vm data len cap : Word) : Memory :=
  storeLE 8 (lockReceiver m sp vm data len cap) (sp + 376) (btcdAMD64ExecuteLoopBase + 31)

/-- The register and memory state at the repeated Step after switching. -/
def AtLock (m : Memory) (sp fs vm g data len cap : Word) (t : State) : Prop :=
  t.pc = btcdAMD64EngineStepBase ∧ t.regs 4 = sp + 376 ∧ t.regs 5 = sp + 400 ∧
  t.regs 0 = vm ∧ t.regs 14 = g ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.mem = switched m sp vm data len cap

/-- The first 320 frame bytes and the engine are the only potential writes
up to the Step epilogue. -/
theorem lockReceiver_read {a : Word} {n : Nat} (stack : DisjointRead sp 320 a n)
    (away : DisjointRead vm 440 a n) (m : Memory) (data len cap : Word) :
    readLE (lockReceiver m sp vm data len cap) a n = readLE m a n :=
  (lockCopy_framed _ _ _ _ _ (away.storeField 176 88 (by decide))).trans
    ((scratch_framed _ _ _ _ _ _ _ stack).trans (lockIndex_framed _ _ _ _ away))

/-- The entire original caller state above the temporary survives. -/
theorem SavedCalls.lock (saved : SavedCalls m sp vm bp ra)
    (apart : DisjointRead sp 440 vm 440) (data len cap : Word) :
    SavedCalls (lockReceiver m sp vm data len cap) sp vm bp ra := by
  have low : DisjointRead sp 320 (sp + 368) 72 := by
    simpa using (show DisjointRead (sp + 0#64) 320 (sp + 368) 72 from
      DisjointRead.atOffsets _ (by decide))
  exact saved.keep fun off fit => lockReceiver_read (low.field off 8 fit)
    ((apart.flip.field 368 72 (by decide)).field off 8 fit) _ _ _ _

/-- The actual Step return clears the done bit and error. Its caller
checks both and repeats the call on the original engine. -/
theorem callLock (access : StepAccess p sp vm g data bytes)
    (method : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (loop : Mapped btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop m)
    (exec : UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (saved : SavedCalls m sp vm bp ra) (top : r 4 = sp + 128)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase + 1765, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64EngineStepBase ∧ t.regs 4 = sp + 376 ∧ t.regs 5 = sp + 400 ∧
      t.regs 0 = vm ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.mem = storeLE 8 m (sp + 376) (btcdAMD64ExecuteLoopBase + 31)) := by
  obtain ⟨_, _, _, _, receiver, link, base, _⟩ := saved
  obtain ⟨_, ⟨pc, a, fl, mem, tls⟩, path, _, last, dest, rsp, rbp, reg, seg, low, high,
      memory, cont, err, _⟩ :=
    leaveMore (f := f) (fs := fs) method access.step access.read top base link
  dsimp only at dest rsp rbp reg seg low high memory cont err
  subst pc mem tls
  obtain ⟨_, v, tail, entry, rsp', rbp', g', fs', lo', hi', vm', mem'⟩ :=
    again (f := fl) (fs := fs) loop exec access.read access.write rsp receiver cont err
  exact ⟨by dsimp only; decide, v, (path.tail last).trans tail, entry, rsp', rbp'.trans rbp,
    vm', g'.trans reg, fs', lo'.trans (low.trans lo), hi'.trans (high.trans hi), mem'⟩

end BtcLean.Impl.ISA.X86.Execute
