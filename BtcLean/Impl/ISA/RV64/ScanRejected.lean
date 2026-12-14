import BtcLean.Impl.ISA.RV64.ScanFailure

/-!
  # The checked malformed return from RV64 ScriptHasOpSuccess

  A malformed push leaves Next with a boxed error. The scanner
  observes only the false Boolean result, as on ordinary exhaustion.

  Checked claims:
  * The failed cursor determines the argument strings and helper calls.
  * The checked scanner returns zero through the saved caller link,
    preserving the script and protected reads outside the stack.
  * Its local tokenizer retains the boxed error from the failed call.
-/

namespace BtcLean.Impl.ISA.RV64.Scan

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word} {bytes : List UInt8}
  {protect : Word → Prop} {respond : State → Option State}

/-- The scanner has restored the caller and returned zero with a boxed
error on its stack. The script and protected reads outside both frames
are unchanged. -/
def MalformedResult (protect readable : Word → Prop) (sp : Word) (r : Nat → Word)
    (m : Memory) (bytes : List UInt8) (active call t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
  Keep protect sp m t.mem ∧
  (∀ i, ∀ hi : i < bytes.length, t.mem (r 10 + word i) = bytes[i].toBitVec) ∧
  Rejected protect readable active.mem t.mem (sp + 16) btcdRV64ErrorITabBase
    (message call.mem (Next.strings call.regs))

/-- The linked scanner returns zero on the independent malformed
verdict. The checked path identifies the failed token, concatenation
arguments, two external responses and exact published error. -/
theorem returns_malformed (access : Access p sp (r 27) (r 10) bytes)
    (layout : Layout protect p.readable m sp (r 10) (r 27) bytes.length)
    (error : ∀ op, Next.ErrorAccess p sp op)
    (stack : r 2 = sp + 104) (size : r 11 = word bytes.length) (even : r 1 &&& ~~~1 = r 1)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (contents : ∀ (i : Nat) (hi : i < bytes.length), m (r 10 + word i) = bytes[i].toBitVec)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ (r 12).toNat)
    (limit : (r 12).toNat < 2 ^ 63) (invalid : Script.OpSuccessScan.scan bytes = .malformed)
    (runtime : Runtime respond protect p.readable sp (r 1) (r 10) (r 27) bytes (r 12).toNat m) :
    ∃ (i : Nat) (_hi : i < bytes.length) (why : PushFailure) (active s u : State),
      Script.Token.read bytes[i] (bytes.drop (i + 1)) = none ∧
      CheckedTrace p ⟨btcdRV64ScanBase, r, m⟩ active ∧ active.pc = btcdRV64NextBase ∧
      active.regs 10 = sp + 16 ∧
      ScriptView active.mem (sp + 16) (r 10) bytes i ∧
      FailedAt active.mem (r 10) bytes[i] i bytes.length why ∧ CheckedTrace p active s ∧
      Next.ConcatArgs s.mem (Next.frame sp) (r 27) bytes[i] why s.regs ∧
      Next.ViaError p respond why s u ∧
      Returns p u (MalformedResult protect p.readable sp r m bytes active s) := by
  obtain ⟨args, heap, i, hi, path, link, top, tok, thread, keep, saved, input, bad⟩ :=
    reach_malformed access layout stack size disabled contents bound fits limit invalid
  have h : Access p sp (args 27) (r 10) bytes := by rwa [thread]
  have room : (readLE heap (args 27 + 16) 8).toNat < sp.toNat := by
    rw [thread, keep _ _ layout.guard layout.guardSafe]
    exact layout.stack
  have current := layout.current keep
  have push := h.push link top tok current.code.1 room input hi bound fits limit
  have service := runtime (bytes.drop i) args heap link top tok thread
    ⟨keep, saved, i, hi.le, rfl, input⟩
  obtain ⟨why, s, cur, out, reason, trace, actual, calls, _, ⟨pc, rs, result⟩, tail, _, ret,
    back, _, rsp, g, no, preserved, boxed⟩ :=
    Next.checked_failed_read push (by rw [top]; exact error _) (by rw [top, tok]; exact current)
      (by rw [top, thread]; exact service) bad
  dsimp only at back rsp g no preserved boxed
  rw [top, thread] at actual
  rw [top, tok] at preserved
  rw [tok] at boxed
  rw [link] at back
  subst pc
  have stable : Keep protect sp m result :=
    Outside.next keep preserved (fun _ _ safe => Clear.nested safe)
  have caller := (preserved _ _ layout.caller (caller_away sp)).trans saved
  have mapped := Outside.mapped stable layout.protectedScan layout.scanText layout.scan
  obtain ⟨before, t, run, last, step, dest, spEq, ra, tg, value, mem⟩ :=
    returnFalse access mapped (rsp.trans top) caller even no
  refine ⟨i, hi, why, _, s, _, bad, path, rfl, tok, input.view, reason, trace, actual, calls,
    before, t, (tail.tail ret).trans run, last, step, dest, ra, spEq.trans stack.symm,
    tg.trans (g.trans thread), value, ?_, ?_, ?_⟩
  all_goals rw [mem]
  · exact stable
  · exact fun j hj => (Outside.byte stable layout.script layout.safe.1 hj).trans (contents j hj)
  · exact boxed

end BtcLean.Impl.ISA.RV64.Scan
