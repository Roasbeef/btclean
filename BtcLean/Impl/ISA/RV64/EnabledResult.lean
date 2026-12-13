import BtcLean.Impl.ISA.RV64.EnabledFailure
import BtcLean.Impl.ISA.RV64.EnabledSuccess
import BtcLean.Impl.ISA.LiveOutcome

/-!
  # All RV64 tokenizer outcomes with the Go barrier enabled

  Checked claims:
  * Next returns the exact presence bit for the Lean token reader
    and either publishes the token, installs the error or leaves the
    exhausted receiver unchanged.
  * Only the mapped string, conversion and flush helpers can take
    external steps. All paths restore the caller on sufficient stack.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Barrier (CursorAfter)

set_option maxRecDepth 8192

/-- Reservation coverage for an in-range read. Protected caller reads
outside Next's writes must remain live for the duration of the call. -/
def ReadBarrier (respond : State → Option State) (protect : Word → Prop)
    (r : Nat → Word) (m : Memory) (data : Word) (bytes : List UInt8) (pos cap : Nat) : Prop :=
  ∀ lt : pos < bytes.length, ∃ guard,
    (∀ a n, Span protect a n → (writes (r 2) (r 10)).Away a n → Span guard a n) ∧
    PushFrame guard (r 2) (r 10) data bytes.length ∧
    Reservations respond guard r m data bytes[pos] pos bytes.length cap

section

variable (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos cap : Nat) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (aligned : r 1 &&& ~~~1 = r 1)
    (input : LiveCursor m (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap)
    (link : StackSlot (frame (r 2)) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (spill : StackSlot (frame (r 2) + 112) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    {respond : State → Option State} {protect readable : Word → Prop}
    (layout : ErrorLayout protect readable m (r 2) (r 10))
    (runtime : ErrorRuntime respond protect readable
      ⟨btcdRV64NextBase, r, m⟩ (frame (r 2)) (r 27))
    (jump : (writes (r 2) (r 10)).Image protect m btcdRV64GCWriteBarrier2TrampolineBase
      btcdRV64GCWriteBarrier2Trampoline)
    (barrier : ErrorBarrier respond protect readable ⟨btcdRV64NextBase, r, m⟩
      (r 2) (r 27) (r 10))
    (success : ReadBarrier respond protect r m data bytes pos cap)

include r m data bytes pos cap bound fits limit stack aligned input link spill safe respond
  protect readable layout runtime jump barrier success

/-- On each successful return, the new processor cursor is in bounds
for the buffer identified by the caller's protected pointer chain. -/
theorem returns_next_enabled_cursor :
    Run (Helper respond) ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      (t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
       (writes (r 2) (r 10)).Preserves protect m t.mem ∧
       LiveOutcome protect readable m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase
         btcdRV64SuccessBase btcdRV64Barrier btcdRV64ErrorITabBase bytes pos cap (t.regs 10)) ∧
      (t.regs 10 = 1 → CursorAfter
        (fun a => Span protect a 8 ∧ (writes (r 2) (r 10)).Away a 8) m t.mem (r 27))) := by
  have code := layout.code.2.2
  have slot {a : Word} {n : Nat} (safe : DisjointRead (frame (r 2)) 104 a n) :
      Apart (frame (r 2)) a n := fun i hi => le_trans (by decide : 8 ≤ 104) (safe i hi)
  by_cases lt : pos < bytes.length
  · cases parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) with
    | none =>
      apply WithCalls.map (returns_of_failed_read_enabled r m data bytes pos cap lt bound fits limit
        stack input.view input.capacity input.clear input.live link spill
        safe layout runtime input.enabled aligned jump barrier parsed)
      rintro t ⟨pc, ra, sp, g, no, keep, _, _, _, _, _, _, bad⟩
      refine ⟨⟨pc, ra, sp, g, keep, ?_⟩, fun h => (by rw [no] at h; contradiction)⟩
      rw [LiveOutcome, read_at lt, parsed, ite_eq_left lt]
      exact ⟨no, _, bad⟩
    | some pair =>
      obtain ⟨token, rest⟩ := pair
      obtain ⟨guard, cover, live, service⟩ := success lt
      have run := returns_of_read_enabled_cursor r m data bytes pos cap lt bound fits limit
        layout.code.1 stack aligned input link spill safe layout.flag.2.2
        (slot code.1) code.2.2 code.2.1 live service parsed
      apply WithCalls.map (WithCalls.weaken run (other := Helper respond)
        (fun _ _ h => Or.inr h))
      rintro t ⟨⟨pc, ra, sp, g, yes, keep, pub⟩, inRange⟩
      have cursor : CursorAfter
          (fun a => Span protect a 8 ∧ (writes (r 2) (r 10)).Away a 8) m t.mem (r 27) := by
        apply inRange.prepend
        rintro a ⟨span, away⟩
        exact ⟨⟨cover a 8 span away, away.2.2, slot away.1, away.2.1⟩, rfl⟩
      refine ⟨⟨pc, ra, sp, g, ?_, ?_⟩, fun _ => cursor⟩
      · exact fun a n span away => keep a n (cover a n span away) away.2.2 (slot away.1) away.2.1
      · rw [LiveOutcome, read_at lt, parsed]
        exact ⟨yes, pub⟩
  · have done := Nat.le_of_not_gt lt
    apply WithCalls.map (run_of_finishes (returns_false_of_stopped r m layout.code.1 stack
      (slot code.1) link.1 aligned (stopped_at_end input.view bound done)))
    rintro t ⟨pc, ra, sp, g, no, mem⟩
    refine ⟨⟨pc, ra, sp, g, ?_, ?_⟩, fun h => (by rw [no] at h; contradiction)⟩
    · rw [mem]
      exact fun _ _ _ away => (slot away.1).read_store _ _
    · rw [LiveOutcome, List.drop_eq_nil_of_le done, ISA.Scan.read, ite_eq_right lt, mem]
      exact ⟨no, SameReceiver.write (fun _ _ _ => rfl) link.1⟩

/-- With the barrier enabled, sufficient stack and the stated runtime
contracts, Next returns true exactly for a successful token read. -/
theorem returns_next_enabled :
    Run (Helper respond) ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      (writes (r 2) (r 10)).Preserves protect m t.mem ∧
      LiveOutcome protect readable m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase
        btcdRV64SuccessBase btcdRV64Barrier btcdRV64ErrorITabBase bytes pos cap (t.regs 10)) := by
  apply WithCalls.map (returns_next_enabled_cursor r m data bytes pos cap bound fits limit
    stack aligned input link spill safe layout runtime jump barrier success)
  exact fun _ result => result.1

end

end BtcLean.Impl.ISA.RV64.Next
