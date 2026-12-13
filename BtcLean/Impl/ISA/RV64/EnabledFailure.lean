import BtcLean.Impl.ISA.RV64.Failure
import BtcLean.Impl.ISA.RV64.EnabledError

/-!
  # Failed reads with enabled Go barriers on RV64

  The Go runtime has already allocated a message and a box by the
  time the tokenizer tests the barrier. Both now require protection
  across the reservation, together with the live caller fields.

  Checked claims:
  * Every malformed read at an active cursor reaches its matching
    helpers, publishes the boxed error and returns false, given
    sufficient stack and the stated runtime and memory conditions.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 8192

/-- External steps are confined to the two error helpers and the
flush wrapper, each at its pinned entry with the mapped bytes. -/
def Helper (respond : State → Option State) (s t : State) : Prop :=
  ErrorCall respond s t ∨ Barrier.FlushCall respond s t

/-- At a reached boxing return the runtime supplies a buffer layout
and space for the barrier's saves outside the live caller fields and
the new allocations. Only an oversized request needs a flush response. -/
def ErrorBarrier (respond : State → Option State) (protect readable : Word → Prop)
    (entry : State) (sp g tok : Word) : Prop :=
  ∀ (why : PushFailure) (s : State) (msg : List (BitVec 8)),
    Through step (ErrorCall respond) entry s → s.pc = afterBox why →
    s.regs 2 = frame sp → s.regs 27 = g →
    PackedError protect readable s.mem (s.regs 10) msg →
    ∃ guard live machine p start limit,
      (∀ a n, Span protect a n → (writes sp tok).Away a n → Span guard a n) ∧
      Span guard tok 88 ∧ Span guard (frame sp) 8 ∧
      ErrorLive guard s.mem (s.regs 10) ∧
      Available false respond guard live machine p start limit
        (store64 s.mem (tok + 72) btcdRV64ErrorITabBase) (frame sp) g
        (Pair.link (.failure why))

/-- The enabled barrier leaves the rejected read's exact message,
non-nil interface, advanced ordinal and original cursor and data intact.
The linked call returns false and preserves protected disjoint reads. -/
theorem returns_of_failed_read_enabled (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (view : Btcd.RiscV.Tokenizer.ScriptView m (r 10) data bytes pos)
    (capacity : readLE m (r 10 + 16) 8 = word cap)
    (clear : readLE m (r 10 + 72) 8 = 0)
    (tables : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (link : StackSlot (frame (r 2)) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (spill : StackSlot (frame (r 2) + 112) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    {respond : State → Option State} {protect readable : Word → Prop}
    (layout : ErrorLayout protect readable m (r 2) (r 10))
    (runtime : ErrorRuntime respond protect readable ⟨btcdRV64NextBase, r, m⟩ (frame (r 2)) (r 27))
    (enabled : readLE m btcdRV64Barrier 4 ≠ 0)
    (aligned : r 1 &&& ~~~1 = r 1)
    (jump : (writes (r 2) (r 10)).Image protect m btcdRV64GCWriteBarrier2TrampolineBase
      btcdRV64GCWriteBarrier2Trampoline)
    (barrier : ErrorBarrier respond protect readable ⟨btcdRV64NextBase, r, m⟩
      (r 2) (r 27) (r 10))
    (bad : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = none) :
    Run (Helper respond) ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
      (writes (r 2) (r 10)).Preserves protect m t.mem ∧
      ∃ why s, FailedAt m data bytes[pos] pos bytes.length why ∧
        Reaches ⟨btcdRV64NextBase, r, m⟩ s ∧ s.pc = btcdRV64ConcatString4Base ∧
        ConcatArgs s.mem (frame (r 2)) (r 27) bytes[pos] why s.regs ∧
        Rejected protect readable m t.mem (r 10) btcdRV64ErrorITabBase
          (message s.mem (strings s.regs))) := by
  have code := layout.code.2.2
  obtain ⟨why, s, cur, heap, reason, path, pc, args, prefixPath, sp, thread,
    old, all, ret, ptr, value⟩ :=
    box_of_failed_read r m data bytes pos cap lt bound fits limit stack
      view capacity clear tables link spill safe layout runtime bad
  have on : readLE heap btcdRV64Barrier 4 ≠ 0 := by
    rw [all _ _ layout.barrier layout.flag]
    exact enabled
  obtain ⟨guard, live, machine, p, start, stop, cover, receiver, saved, box, ready⟩ :=
    barrier why _ _ prefixPath rfl sp thread value
  rw [← thread] at ready
  have stable := cover _ _ layout.code.2.1 code
  have stub := (jump.after all).afterStore 8 btcdRV64ErrorITabBase
    (jump.2.2.2.2.storeField 72 8 (by decide))
  have run := returns_error_enabled cur heap why (r 10) (r 1) (r 2)
    (layout.code.after all) code.2.2 link.1.flip sp ret aligned ptr layout.flag.2.2
    on receiver stable saved stub ready
  apply WithCalls.prepend (Through.weaken prefixPath (fun _ _ h => Or.inl h))
  apply WithCalls.map (WithCalls.weaken run (fun _ _ h => Or.inr h))
  rintro t ⟨ra, out, rsp, g, no, _, intact⟩
  refine ⟨ra, out, rsp, g.trans thread, no, ?_,
    why, s, reason, path, pc, args, ?_⟩
  · intro a n safe away
    exact (intact.read (cover a n safe away)).trans
      ((setError_framed _ _ _ _ _ _ away.2.2).trans (all a n safe away))
  · have bump : Attempted (r 10) m (advanced r m) :=
      attempted _ _ _ _ _ link.1 (advanced_ordinal r m)
    exact bump.reject_kept old layout.receiver value (by decide) receiver box intact

end BtcLean.Impl.ISA.RV64.Next
