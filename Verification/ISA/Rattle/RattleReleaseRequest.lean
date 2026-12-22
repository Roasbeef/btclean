import RattleVerifyReady
import RattleSegmentRun

/-!
  # The final Core array traversal and sized delete CALL

  The loop advances by one 24-byte header. Its final iteration reaches the
  last slot, reads the capacity pointer and computes the size passed to
  the service. The first ADD overwrites the incoming arithmetic flags.

  Checked claims:
  * Five cycles reach the end of the array for every incoming flag setting.
  * Six more cycles issue the sized delete with its return link and arguments.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open Verify

set_option maxRecDepth 65536

variable {p : RV64.Permissions} {base fs sp first stop size : Word} {m : Memory}
  {r : Nat → Word} {f : Flags} {ok : Bool}

private def endState (base fs stop : Word) (r : Nat → Word) (m : Memory) : State :=
  ⟨base + 813, put (put (put r 0 (r 14)) 0 stop) 14 stop, .compare true stop stop, m, fs⟩

private theorem reached_end (mapped : Mapped base part m)
    (ex : UserSpan p.executable base part.size) (done : r 14 + 24 = stop)
    (last : r 3 = stop) (small : (base + 813).toNat < 2 ^ 47) :
    Segment p ⟨base + 798, r, f, m, fs⟩
      (fun k t => k = 5 ∧ t = endState base fs stop r m) := by
  rattle_block mapped
  rw [done, last, ite_eq_right (by simp)]
  exact Segment.stop small ⟨rfl, rfl⟩

set_option maxHeartbeats 640000 in
-- The kernel checks both decoder configurations over the two trailing blocks.
private theorem issue (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (aligned : sp.toNat % 8 = 0) (leave : Leaving sp first stop ok r)
    (nonnull : first ≠ 0) (limit : readLE m (sp + 2000#64) 8 = first + size)
    (target : (base + 0x2cd7f0).toNat < 2 ^ 47) (ex : UserSpan p.executable base part.size) :
    Segment p (endState base fs stop r m) (fun k t =>
      k = 6 ∧ t.mem = storeLE 8 m (sp + 1864#64) (base + 836) ∧
      DeleteAt base sp fs 836 first size m t ∧
      t.regs 5 = sp + 2624 ∧ t.regs 12 = answer ok) := by
  obtain ⟨top, bp, start, _, yes⟩ := leave
  unfold endState
  rattle_block mapped
  rw [start, ite_eq_right (by simpa using nonnull)]
  rattle_block mapped
  simp only [top, bp, VectorFrame.zeroAdd, BitVec.sub_eq_add_neg,
    BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [limit, start]
  refine ⟨Spend.xSlot access (by decide), frame_slot aligned (by decide),
    Spend.xSlot write (by decide), frame_slot aligned (by decide), ?_⟩
  rw [show (818#64 + (7#64 + (3#64 + (3#64 + (5#64 + BitVec.ofInt 64 2938028))))) =
    0x2cd7f0#64 by decide]
  refine Segment.stop ?_ ?_
  · exact target
  refine ⟨rfl, rfl, ⟨rfl, rfl, rfl, Scan.read_eight .., rfl, ?_, ?_⟩, bp, yes⟩
  · dsimp only
    rw [← BitVec.sub_eq_add_neg, BitVec.add_comm first, BitVec.add_sub_cancel]
    rfl
  have same (a : Word) : a + 0#64 = a := BitVec.add_zero a
  simpa only [same] using
    Scan.Framed.write (sp := sp + 1864#64) (off := 0#64) (width := 8) (v := base + 836#64)
      (size := 104) (m := m) (heap := m) (by decide) (fun _ _ _ => rfl)

/-- The last loop iteration reaches the sized delete in eleven cycles
with the exact pointer, allocation size and link. The checked path
uses the incoming flags. The processor proof permits all initial flags. -/
theorem release_call (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (aligned : sp.toNat % 8 = 0) (leave : Leaving sp first stop ok r)
    (done : r 14 + 24 = stop) (nonnull : first ≠ 0)
    (limit : readLE m (sp + 2000#64) 8 = first + size)
    (target : (base + 0x2cd7f0).toNat < 2 ^ 47) (ex : UserSpan p.executable base part.size) :
    ∃ call, CheckedTrace p ⟨base + 798, r, f, m, fs⟩ call ∧
      Runs false ⟨base + 798, r, .unknown, m, fs⟩ call 11 ∧
      call.mem = storeLE 8 m (sp + 1864#64) (base + 836) ∧
      DeleteAt base sp fs 836 first size m call ∧
      call.regs 5 = sp + 2624 ∧ call.regs 12 = answer ok := by
  have small : (base + 813).toNat < 2 ^ 47 := (ex.2 813 (by decide)).1
  obtain ⟨_, _, _, before, _, _, rfl⟩ :=
    reached_end (f := f) (fs := fs) mapped ex done leave.2.2.2.1 small
  obtain ⟨_, _, _, _, run, rfl, rfl⟩ :=
    reached_end (f := .unknown) (fs := fs) mapped ex done leave.2.2.2.1 small
  obtain ⟨_, _, t, after, tail, rfl, args⟩ :=
    issue (fs := fs) mapped access write aligned leave nonnull limit target ex
  exact ⟨t, before.trans after, run.append tail, args⟩

#assert_axioms release_call

end BtcLean.Impl.ISA.X86.Rattle
