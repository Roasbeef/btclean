import BtcLean.Impl.ISA.X86.Failure
import BtcLean.Impl.ISA.X86.EnabledError

/-!
  # Failed reads with enabled Go barriers on x86-64

  The Go runtime has already allocated a message and a box by the
  time the tokenizer tests the barrier. Both now require protection
  across the reservation, together with the live caller fields.

  Checked claims:
  * Every malformed read at an active cursor reaches its matching
    helpers, publishes the boxed error and returns false, given
    sufficient stack and the stated runtime and memory conditions.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Apart DisjointRead)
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
    (entry : State) (sp g tok fs : Word) : Prop :=
  ∀ (why : PushFailure) (s : State) (msg : List (BitVec 8)),
    Through step (ErrorCall respond) entry s → s.pc = afterBox why →
    s.regs 4 = frame sp → s.regs 14 = g → s.fsBase = fs →
    PackedError protect readable s.mem (s.regs 0) msg →
    ∃ guard live machine p start limit,
      (∀ a n, Span protect a n → (writes sp tok).Away a n → Span guard a n) ∧
      Span guard tok 88 ∧ Span guard (sp - 8) 8 ∧
      ErrorLive guard s.mem (s.regs 0) ∧
      Available false respond guard live machine p start limit
        (store64 s.mem (tok + 72) btcdAMD64ErrorITabBase) (frame sp) g
        (Pair.link (.failure why)) fs

/-- The enabled barrier leaves the rejected read's exact message,
non-nil interface, advanced ordinal and original cursor and data intact.
The linked call returns false and preserves protected disjoint reads. -/
theorem returns_of_failed_read_enabled (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (low : r 46 = 0) (high : r 47 = 0)
    (view : Btcd.RiscV.Tokenizer.ScriptView m (r 0) data bytes pos)
    (capacity : readLE m (r 0 + 16) 8 = word cap)
    (clear : readLE m (r 0 + 72) 8 = 0)
    (tables : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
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
    (enabled : readLE m btcdAMD64Barrier 4 ≠ 0)
    (barrier : ErrorBarrier respond protect readable ⟨btcdAMD64NextBase, r, f, m, fs⟩
      (r 4) (r 14) (r 0) fs)
    (bad : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = none) :
    Run (Helper respond) ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧
      (writes (r 4) (r 0)).Preserves protect m t.mem ∧
      ∃ why s entry, FailedAt m data bytes[pos] pos bytes.length why ∧
        Reaches ⟨btcdAMD64NextBase, r, f, m, fs⟩ s ∧ s.pc = btcdAMD64ConcatString4Base ∧
        s.mem = store64 entry (frame (r 4) - 8) (afterConcat why) ∧
        ConcatArgs entry (frame (r 4)) (r 4 - 8) (r 14) 0 0 bytes[pos] why s.regs ∧
        Rejected protect readable m t.mem (r 0) btcdAMD64ErrorITabBase
          (message s.mem (strings s.regs))) := by
  have code := layout.code.2.2
  obtain ⟨why, s, entry, cur, cc, heap, reason, path, pc, mem, args,
    prefixPath, sp, thread, l, h,
    old, all, back, ptr, value⟩ :=
    box_of_failed_read r f m fs data bytes pos cap lt bound fits limit stack low high
      view capacity clear tables link spill recordSlot safe layout runtime bad
  have on : readLE heap btcdAMD64Barrier 4 ≠ 0 := by
    rw [all _ _ layout.barrier layout.flag]
    exact enabled
  obtain ⟨guard, live, machine, p, start, stop, cover, receiver, saved, box, ready⟩ :=
    barrier why _ _ prefixPath rfl sp thread rfl value
  rw [← thread] at ready
  have stable := cover _ _ layout.code.2.1 code
  have awayPC := caller_away layout.ret
  have run := returns_error_enabled cur cc heap fs why (r 0) (readLE m (r 4) 8) (r 4) (r 5)
    (layout.code.after all) code.2.2 link.1.flip layout.ret sp back
    (all _ _ layout.caller awayPC) ptr layout.flag.2.2 on receiver stable saved
    (cover _ _ layout.caller awayPC) l h ready
  apply WithCalls.prepend (Through.weaken prefixPath (fun _ _ h => Or.inl h))
  apply WithCalls.map (WithCalls.weaken run (fun _ _ h => Or.inr h))
  rintro t ⟨ra, rsp, out, g, base, ll, hh, no, _, intact⟩
  refine ⟨ra, rsp, out, g.trans thread, base, ll.trans low.symm, hh.trans high.symm, no, ?_,
    why, s, entry, reason, path, pc, mem, args, ?_⟩
  · intro a n safe away
    exact (intact.read (cover a n safe away)).trans
      ((setError_framed _ _ _ _ _ _ away.2.2).trans (all a n safe away))
  · have bump : Attempted (r 0) m (advanced r m) :=
      attempted _ _ _ _ _ link.1 (advanced_ordinal r m)
    exact bump.reject_kept old layout.receiver value (by decide) receiver box intact

end BtcLean.Impl.ISA.X86.Next
