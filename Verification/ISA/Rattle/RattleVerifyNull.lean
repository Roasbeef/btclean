import RattleVerifyItems
import BtcLean.Impl.ISA.X86.VerifyStackBeforeNull

/-!
  # The two null-item cleanup paths

  A failed signature test leaves only an empty result. A hash
  mismatch can leave a null slot after both original payloads.
  They share the same final array release.

  Checked claims:
  * The sole null item skips the payload delete.
  * A trailing null item skips the delete after both input releases.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp)
open Core.StackItems (withRegion withItems Items prior regionSpan restrictFresh)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array ptr address : Word} {items : Items}
  {ok : Bool} {s : State} {m : Memory} {signature key : List UInt8}

/-- The empty result owns a single null item, so the only service
needed by the main destructor is the full array release. -/
theorem last_empty (frame : ReleaseFrame flags array (array + 24) ok s)
    (pc : s.pc = coreAMD64VerifyScriptBase + 750) (empty : readLE s.mem array 8 = 0)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + 96#64)
    (slots : DataAllocation live permissions array 96) :
    LastStack flags ok array [] s := by
  have read : UserSpan permissions.readable array 96 := slots.1.2.1
  have env := frame.env
  have start := destroyFirst (f := s.flags) (fs := s.fsBase) env.code.1 frame.bounds
    (by simp) (by simpa using read.field 0 24 (by decide)) empty env.code.2.1
  have eq : (⟨coreAMD64VerifyScriptBase + 750, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s :=
    by rw [← pc]
  rw [eq] at start
  obtain ⟨_, t, path, next, fs, mem, state, cursor, _⟩ := start
  have thread := fs.trans frame.tls
  have last := last_array (flags := flags) (s := t) (by rw [thread, mem]; exact env)
    thread next state cursor (by rw [mem]; exact limit) slots
  exact last.beforeEmpty path mem

private theorem keep_live {heap : Memory}
    (keep : Verify.Retained (withItems (withRegion live array 96) items) sp m heap) :
    Verify.Retained live sp m heap :=
  fun a k span gap => keep a k (span.mono fun _ hx => .inl (.inl hx)) gap

/-- A hash mismatch leaves both operands and a null item. The null
pointer causes no delete after the two payloads have been released. -/
theorem last_pair_empty (frame : ReleaseFrame flags array (array + 72) false s)
    (pc : s.pc = coreAMD64VerifyScriptBase + 750)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + 96#64)
    (storage : Eval.Payload.Appended permissions live s.mem array 4
      [(ptr, signature), (address, key)])
    (empty : readLE s.mem (array + 48) 8 = 0) :
    LastStack flags false array [(ptr, signature), (address, key)] s := by
  have env := frame.env
  rw [← frame.tls] at env
  obtain ⟨pending, slots⟩ := array_pending (by simp) storage
  obtain ⟨a, first, next, tls, leave, cur, f, one, pendingTail, releases⟩ :=
    pending.releaseBefore env (pending.firstBefore env pc frame.bounds (by simp))
      (stackReleases (array := array) (count := 4) _ s)
  obtain ⟨b, second, step, fs, endAt, item, g, two, _⟩ :=
    pendingTail.releaseBefore f (pendingTail.nextBefore f next leave cur (by simp)) releases
  have spills : Span live (sp + 1864#64) 104 := held (by decide)
  have gap := (slots.apart spills).flip.field 48 8 (by decide)
  have area := (regionSpan live slots.2.2.2.1.le).field 48 8 (by decide)
  have read : UserSpan permissions.readable array 96 := slots.1.2.1
  have tail : readLE b.mem (array + 48) 8 = 0 :=
    (two _ _ (prior _ area) gap).trans ((one _ _ (prior _ area) gap).trans empty)
  have stop : Leaving sp array (array + 24 + 24 + 24) false b.regs := by
    rw [BitVec.add_assoc array, BitVec.add_assoc array]
    exact endAt
  have last : readLE b.mem (array + 24 + 24) 8 = 0 := by rw [BitVec.add_assoc]; exact tail
  have load : UserSpan permissions.readable (array + 24 + 24) 8 := by
    rw [BitVec.add_assoc]
    exact read.field 48 8 (by decide)
  have keepA := keep_live one
  have keepB := keep_live two
  have cap := (keepB.slot f.frame 2000#64 (by decide) (by decide)).trans
    ((keepA.slot env.frame 2000#64 (by decide) (by decide)).trans limit)
  obtain ⟨_, t, path, site, thread, mem, state, cursor, _⟩ :=
    g.advanceSlot step stop item (by simp) load last
  have ready := last_array (flags := flags) (s := t) (by rw [thread, mem]; exact g)
    (thread.trans (fs.trans (tls.trans frame.tls))) site state cursor
    (by rw [mem]; exact cap) slots
  exact ((ready.beforeEmpty path mem).prepend second keepB).prepend first keepA

#assert_axioms last_empty
#assert_axioms last_pair_empty

end BtcLean.Impl.ISA.X86.Rattle
