import RattleReleaseSelected
import BtcLean.Impl.ISA.X86.VerifyZeroPublic

/-!
  # The x86-64 destructor with a key between two null headers

  A mismatched key hash leaves three live items in the four-slot array.
  The first and last have no allocation. The destructor skips the first
  pointer, releases the key and skips the last pointer before releasing
  all 96 bytes of the array.

  Checked claims:
  * The active stack issues exactly the key and array requests, in order.
  * The array response retains the return frame and the false verdict.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open VerifyWitness (sp)
open Core.StackItems (withRegion prior regionSpan restrictFresh)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array : Word} {s : State} {key : List UInt8}

/-- The two empty slots require no payload deletes. The key delete
precedes the four-slot array call and its checked return state. -/
theorem last_middle_key (frame : ReleaseFrame flags array (array + 72) false s)
    (pc : s.pc = coreAMD64VerifyScriptBase + 750)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + 96#64)
    (storage : Eval.Payload.Initial.Entries permissions live s.mem array 4
      [(0, []), (keySlot, key)])
    (empty : readLE s.mem (array + 48) 8 = 0) :
    LastStack flags false array [(keySlot, key)] s := by
  have env := frame.env
  rw [← frame.tls] at env
  obtain ⟨data, owned, slots⟩ := storage
  have pos : 0 < key.length := by
    cases key with
    | nil => exact absurd (owned.null keySlot (by simp)) (by decide : keySlot ≠ 0)
    | cons => simp
  have spills : Span live (sp + 1864#64) 104 := held (by decide)
  have fit : array.toNat + 96 < 2 ^ 64 := slots.2.2.2.1
  have away := (slots.apart (prior _ spills)).flip
  have read : UserSpan permissions.readable array 96 := slots.1.2.1
  have area := regionSpan live fit.le
  have pending : Verify.Pending permissions (withRegion live array 96) sp s.mem
      (array + 24) [(keySlot, key)] := by
    refine ⟨⟨pos, (owned.extended slots).tail.head pos, .nil⟩, data.tail, ?_,
      read.field 24 24 (by decide), area.field 24 24 (by decide),
      away.field 24 24 (by decide), ?_⟩
    · change (array + 24).toNat + 24 < 2 ^ 64
      rw [BitVec.toNat_add]
      change (array.toNat + 24) % 2 ^ 64 + 24 < 2 ^ 64
      omega
    intro a bs member
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp member)
    exact ((owned.tail.fresh (by simp) pos).apart spills).flip
  have block : DataAllocation live permissions array 96 := restrictFresh slots fun _ hx => .inl hx
  have first := pending.afterInitialNull env pc frame.bounds (by simp)
    (by simp) (by simpa using read.field 0 24 (by decide)) data.head.1.1
  obtain ⟨b, drop, step, fs, endAt, item, next, keep, _⟩ :=
    pending.releaseBefore env first (stackReleases (array := array) (count := 4) _ s)
  have tail : readLE b.mem (array + 48) 8 = 0 :=
    (keep _ _ (prior _ (area.field 48 8 (by decide))) (away.field 48 8 (by decide))).trans empty
  have stop : Leaving sp array (array + 24 + 24 + 24) false b.regs := by
    rw [BitVec.add_assoc array, BitVec.add_assoc array]
    exact endAt
  have last : readLE b.mem (array + 24 + 24) 8 = 0 := by rw [BitVec.add_assoc]; exact tail
  have load : UserSpan permissions.readable (array + 24 + 24) 8 := by
    rw [BitVec.add_assoc]
    exact read.field 48 8 (by decide)
  have kept : Verify.Retained live sp s.mem b.mem :=
    fun _ _ span gap => keep _ _ (span.mono fun _ hx => .inl (.inl hx)) gap
  have cap := (kept.slot env.frame 2000#64 (by decide) (by decide)).trans limit
  obtain ⟨_, t, path, site, thread, mem, state, cursor, _⟩ :=
    next.advanceSlot step stop item (by simp) load last
  have ready := last_array (flags := flags) (s := t) (by rw [thread, mem]; exact next)
    (thread.trans (fs.trans frame.tls)) site state cursor (by rw [mem]; exact cap) block
  exact (ready.beforeEmpty path mem).prepend drop kept

#assert_axioms last_middle_key

end BtcLean.Impl.ISA.X86.Rattle
