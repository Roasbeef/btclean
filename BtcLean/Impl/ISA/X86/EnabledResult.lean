import BtcLean.Impl.ISA.X86.EnabledFailure
import BtcLean.Impl.ISA.X86.EnabledSuccess
import BtcLean.Impl.ISA.LiveOutcome

/-!
  # All x86-64 tokenizer outcomes with the Go barrier enabled

  Checked claims:
  * Next returns the exact presence bit for the Lean token reader
    and either publishes the token, installs the error or leaves the
    exhausted receiver unchanged.
  * Only the mapped string, conversion and flush helpers can take
    external steps. All paths restore the caller on sufficient stack.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Apart DisjointRead)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Barrier (CursorAfter)

set_option maxRecDepth 8192

/-- Reservation coverage for an in-range read. Protected caller reads
outside Next's writes must remain live for the duration of the call. -/
def ReadBarrier (respond : State → Option State) (protect : Word → Prop)
    (r : Nat → Word) (m : Memory) (fs data : Word) (bytes : List UInt8) (pos cap : Nat) : Prop :=
  ∀ lt : pos < bytes.length, ∃ guard,
    (∀ a n, Span protect a n → (writes (r 4) (r 0)).Away a n → Span guard a n) ∧
    PushFrame guard (r 4) (r 0) data bytes.length ∧
    Reservations respond guard r m fs data bytes[pos] pos bytes.length cap

section

variable (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos cap : Nat) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (low : r 46 = 0) (high : r 47 = 0)
    (input : LiveCursor m (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap)
    (link : StackSlot (r 4 - 8) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (spill : StackSlot (frame (r 4) + 120) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (recordSlot : StackSlot (frame (r 4) + 72) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (safe : OutsideTables (r 0) 88 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    {respond : State → Option State} {protect readable : Word → Prop}
    (layout : ErrorLayout protect readable m (r 4) (r 0))
    (runtime : ErrorRuntime respond protect readable ⟨btcdAMD64NextBase, r, f, m, fs⟩
      (frame (r 4)) (r 4 - 8) (r 14) fs)
    (barrier : ErrorBarrier respond protect readable ⟨btcdAMD64NextBase, r, f, m, fs⟩
      (r 4) (r 14) (r 0) fs)
    (success : ReadBarrier respond protect r m fs data bytes pos cap)

include r f m fs data bytes pos cap bound fits limit stack low high input link spill
  recordSlot safe respond protect readable layout runtime barrier success

/-- On each successful return, the new processor cursor is in bounds
for the buffer identified by the caller's protected pointer chain. -/
theorem returns_next_enabled_cursor :
    Run (Helper respond) ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      (t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
       t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
       (writes (r 4) (r 0)).Preserves protect m t.mem ∧
       LiveOutcome protect readable m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
         btcdAMD64SuccessBase btcdAMD64Barrier btcdAMD64ErrorITabBase bytes pos cap (t.regs 0)) ∧
      (t.regs 0 = 1 → CursorAfter
        (fun a => Span protect a 8 ∧ (writes (r 4) (r 0)).Away a 8) m t.mem (r 14))) := by
  have code := layout.code.2.2
  have saved {a : Word} {n : Nat} (h : DisjointRead (frame (r 4) - 8) 120 a n) :
      Apart (r 4 - 8) a n ∧ Apart (frame (r 4) + 72) a n := by
    have bp := h.storeField 112 8 (by decide)
    have record := h.storeField 80 8 (by decide)
    rw [show frame (r 4) - 8 + 112#64 = r 4 - 8 by unfold frame; bv_decide] at bp
    rw [show frame (r 4) - 8 + 80#64 = frame (r 4) + 72 by bv_decide] at record
    exact ⟨bp, record⟩
  by_cases lt : pos < bytes.length
  · cases parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) with
    | none =>
      apply WithCalls.map (returns_of_failed_read_enabled r f m fs data bytes pos cap lt bound fits
        limit stack low high input.view input.capacity input.clear input.live link spill recordSlot
        safe layout runtime input.enabled barrier parsed)
      rintro t ⟨pc, sp, bp, g, seg, l, h, no, keep, _, _, _, _, _, _, _, _, bad⟩
      refine ⟨⟨pc, sp, bp, g, seg, l, h, keep, ?_⟩, fun h => (by rw [no] at h; contradiction)⟩
      rw [LiveOutcome, read_at lt, parsed, ite_eq_left lt]
      exact ⟨no, _, bad⟩
    | some pair =>
      obtain ⟨token, rest⟩ := pair
      obtain ⟨guard, cover, live, service⟩ := success lt
      have run := returns_of_read_enabled_cursor r f m fs data bytes pos cap lt bound fits limit
        layout.code.1 stack layout.ret input link spill safe layout.flag.2.2
        (saved code.1).1 code.2.2 code.2.1 recordSlot (saved code.1).2 low high live service parsed
      apply WithCalls.map (WithCalls.weaken run (other := Helper respond)
        (fun _ _ h => Or.inr h))
      rintro t ⟨⟨pc, sp, bp, g, seg, l, h, yes, keep, pub⟩, inRange⟩
      have cursor : CursorAfter
          (fun a => Span protect a 8 ∧ (writes (r 4) (r 0)).Away a 8) m t.mem (r 14) := by
        apply inRange.prepend
        rintro a ⟨span, away⟩
        exact ⟨⟨cover a 8 span away, away.2.2, (saved away.1).1, away.2.1,
          (saved away.1).2⟩, rfl⟩
      refine ⟨⟨pc, sp, bp, g, seg, l, h, ?_, ?_⟩, fun _ => cursor⟩
      · exact fun a n span away =>
          keep a n (cover a n span away) away.2.2 (saved away.1).1 away.2.1 (saved away.1).2
      · rw [LiveOutcome, read_at lt, parsed]
        exact ⟨yes, pub⟩
  · have done := Nat.le_of_not_gt lt
    apply WithCalls.map (run_of_finishes (returns_false_of_stopped r f m fs layout.code.1
      stack (saved code.1).1 link.1 (stopped_at_end input.view bound done)))
    rintro t ⟨pc, sp, bp, g, seg, l, h, no, mem⟩
    refine ⟨⟨pc, sp, bp, g, seg, l, h, ?_, ?_⟩, fun h => (by rw [no] at h; contradiction)⟩
    · rw [mem]
      exact fun _ _ _ away => (saved away.1).1.read_store _ _
    · rw [LiveOutcome, List.drop_eq_nil_of_le done, ISA.Scan.read, ite_eq_right lt, mem]
      exact ⟨no, SameReceiver.write (fun _ _ _ => rfl) link.1⟩

/-- With the barrier enabled, sufficient stack and the stated runtime
contracts, Next returns true exactly for a successful token read. -/
theorem returns_next_enabled :
    Run (Helper respond) ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      (writes (r 4) (r 0)).Preserves protect m t.mem ∧
      LiveOutcome protect readable m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
        btcdAMD64SuccessBase btcdAMD64Barrier btcdAMD64ErrorITabBase bytes pos cap (t.regs 0)) := by
  apply WithCalls.map (returns_next_enabled_cursor r f m fs data bytes pos cap bound fits
    limit stack low high input link spill recordSlot safe layout runtime barrier success)
  exact fun _ result => result.1

end

end BtcLean.Impl.ISA.X86.Next
