import SailExecuteKeyCompareSecond

/-!
  # The paired RV64 byte comparison and return

  Follow the saved commitment and returned digest through the
  comparison trampoline. Execute the linked equality loop and
  its final decoded return.

  Checked claims:
  * The comparison reads twenty bytes from each measured slice.
  * Its paired return reaches opcodeEqual with the measured bit.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (prior)
open PushFixture (ram ordinary below)
open EngineWitness.KeyHash (HashOperands DigestRemoved Compared afterDigestPop compareFields
  poppedAgreement)
open Execute (callMemEqual memEqual)

set_option maxRecDepth 65536

variable {m : Memory} {sig h : List UInt8} {signature key : Script.Token} {v out : State}

/-- The paired comparison uses the two popped addresses and returns
to the measured continuation in opcodeEqual. -/
structure MeasuredEqual (h : List UInt8) (key : Script.Token) (v s t : State) : Prop where
  /-- The two pops and the comparison trampoline are paired. -/
  path : ∃ out, SecondPop v out ∧ Relation.ReflTransGen (PairedIn ram CompareImages) out s
  /-- The linked call receives the commitment, the digest and their common length. -/
  call : s.pc = btcdRV64MemEqualBase ∧ s.regs 1 = btcdRV64OpcodeEqualBase + 108 ∧
    s.regs 10 = 0x9003 ∧ s.regs 11 = EngineWitness.window 4 ∧ s.regs 12 = 20 ∧
    s.mem = afterDigestPop v.mem
  /-- The same memory comparison returns from the linked instructions in both models. -/
  finished : PairedReturnIn ram CompareImages s (· = t)
  /-- The caller receives the result of comparing all twenty bytes. -/
  result : Compared h key v t

/-- The runtime comparison returns one precisely when the hash of
the original key equals the selected commitment. -/
theorem measuredEqual (earlier : SecondPop v out) (start : CheckedTrace comparePolicy v out)
    (done : DigestRemoved v out)
    (items : HashOperands m v.mem sig h signature key) (loaded : Loaded ram CompareImages v.mem) :
    ∃ s t, MeasuredEqual h key v s t := by
  have atJump := loaded.after start
  obtain ⟨ex, image, _⟩ := atJump _ _ .equal
  obtain ⟨access, jump, _⟩ := atJump _ _ .jump
  obtain ⟨_, _, _, _, prior, _, _, _, _, _, pc, top, g, heap, data, len, _, nil, _⟩ := id done
  rw [prior] at heap
  have mem : out.mem = afterDigestPop v.mem := heap
  obtain ⟨saved, first, depth⟩ := compareFields v.mem
  obtain ⟨s, path, atCall, ra, sp, thread, ptr, second, size, hs⟩ :=
    callMemEqual (p := comparePolicy) (r := out.regs) (a := 0x9003)
      image (member_access .equal ex)
      jump (member_access .jump access)
      top nil len ⟨by decide, below (by decide)⟩ ⟨by decide, below (by decide)⟩
      (by rw [mem]; exact saved) (by rw [mem]; exact first)
  rw [← pc] at path
  have run := atJump.after path
  obtain ⟨cx, mapped, _⟩ := run _ _ .compare
  have right := second.trans data
  obtain ⟨before, t, trace, decoded, last, resume, ts, tg, tm, result, correct⟩ :=
    memEqual (p := comparePolicy) (r := s.regs) (a := 0x9003) (b := EngineWitness.window 4)
      mapped (member_access .compare cx)
      (below (by decide)) (heapRead (by decide) (by decide)) (by decide) ptr right size
      (by rw [ra]; decide)
  rw [← atCall] at trace
  have keep := hs.trans mem
  rw [keep] at correct
  have entry := paired_segment_closed ordinary compareClosed atJump path
    (by rw [atCall]; decide)
  have back := compareReturn (t := t) run ⟨before, t, trace, decoded, last, rfl⟩
  exact ⟨s, t, ⟨out, earlier, entry⟩, ⟨atCall, ra, ptr, right, size, keep⟩, back.2,
    ⟨out, s, done, path.mono compareAllowed, atCall, ra, ptr, right, size, keep, back.1⟩,
    resume.trans ra, ts.trans sp, tg.trans (thread.trans g), tm.trans keep,
    by rw [tm, keep, depth], result, correct.trans (poppedAgreement items)⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.measuredEqual

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
