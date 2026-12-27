import BtcLean.Impl.ISA.RV64.GoSha256.CopyStage
import BtcLean.Impl.ISA.RV64.GoSha256.Digest
import BtcLean.Impl.ISA.RV64.GoSha256.Reset
import BtcLean.Impl.ISA.RV64.GoSha256.SumCall

/-!
  # The Sum method of btcd's SHA-256 digest on RV64

  Sum works on a copy of the digest, so that the caller can go on with Write.

  Checked claims:
  * `leads_hash`: the hash of the message is in the frame, and the digest of the
    caller did not change.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word}
  {msg : List UInt8}

/-- The state with the hash in the frame. -/
structure SumStage (p : Permissions) (m : Memory) (r : Nat → Word) (msg : List UInt8)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer. -/
  top : u 2 = r 2 - 224#64
  /-- The goroutine. -/
  routine : u 27 = r 27
  /-- The saved return address. -/
  link : readLE heap (r 2 - 224#64) 8 = r 1
  /-- The saved address of the slice. -/
  ptr : readLE heap (r 2 + 16#64) 8 = r 11
  /-- The saved length of the slice. -/
  size : readLE heap (r 2 + 24#64) 8 = r 12
  /-- The saved capacity of the slice. -/
  cap : readLE heap (r 2 + 32#64) 8 = r 13
  /-- The hash. -/
  hash : slice heap (r 2 - 176#64) 32 = Sha256.sha256 msg
  /-- The memory that differs. -/
  changes : Changes [(r 2 - 528#64, 528), (r 2 + 8#64, 32), (r 27 + 216#64, 1)] m heap

set_option maxRecDepth 65536

/-- The copy of the digest, and the call of checkSum. -/
theorem leads_copied (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SumCall p m r msg) : Leads p lib ⟨4140432#64, r, m⟩ fun t =>
      t.pc = 4140856#64 ∧ CopyStage p m r msg t.regs t.mem := by
  obtain ⟨link, stack, args, guard, flag, room, digest, stream, total, apart⟩ := call
  have code := prog.methods .sha256Sum
  rv_run code
  refine leads_branch (fun _ => ?_) fun no =>
    absurd (room.large (k := 96) (by decide) (by decide)) no
  rv_run code
  rv_go_call leads_record ‹_› with q h after ⟨_⟩
  rv_run code
  refine .done ⟨rfl, ‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  rotate_left 8
  · refine GoDigest.stream_copy stream (GoMove.copy_words (w := 15) fun i lt => ?_)
    interval_cases i <;> simp only [Nat.reduceMul, readMemory, BitVec.add_zero]
  all_goals rv_fact

set_option maxHeartbeats 1000000 in
-- Each round of the loop copies eight bytes one by one.
/-- The hash is copied behind the result of checkSum. -/
theorem leads_hash (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SumCall p m r msg) (stage : CopyStage p m r msg u heap) :
    Leads p lib ⟨4140856#64, u, heap⟩ fun t =>
      t.pc = 4140776#64 ∧ SumStage p m r msg t.regs t.mem := by
  obtain ⟨link, stack, args, guard, flag, room, digest, stream, total, apart⟩ := call
  obtain ⟨prog, u2, u27, u1, u10, ra, ptr, size, cap, held, changes⟩ := stage
  have code := prog.methods .sha256Sum
  rv_go_call leads_digest (msg := msg) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ with q h after ⟨bytes, final⟩
  simp only [u2, u10, subLiteral, addLiterals, BitVec.add_assoc] at after bytes final
  rv_run code 194
  refine (leads_duplicate (n := 4) (w := 5) (d := 11) (s := 7)
    (a := r 2 + 18446744073709551440#64) (b := r 2 + 18446744073709551400#64)
    (exit := 4140698#64) rfl rfl (by decide) (by decide) ?_ keep ?_).bind ?_
  · region
  · intro i lt x heap same
    have code := code.frozen same
    rv_round code lt
  intro ⟨pc, q, h₂⟩ ⟨at_, regs, copied, same, frozen⟩
  simp only [Nat.reduceMul] at at_ regs copied same
  obtain ⟨x, regs⟩ := regs
  subst at_ regs
  have code := code.frozen frozen
  have prog := prog.frozen frozen
  have variant : readLE h (r 2 + 18446744073709551584#64) 1 = 0#64 := by
    have byte := GoDigest.byte_zero.mpr final.variant
    simpa only [BitVec.ofNat_eq_ofNat, addLiterals, BitVec.add_assoc] using byte
  have total : slice h₂ (r 2 - 176#64) 32 = Sha256.sha256 msg := by
    rw [← bytes, show r 2 - 176#64 = r 2 + 18446744073709551440#64 from
      BitVec.sub_eq_add_neg _ _]
    exact Core.Sha.slice_congr fun i lt => same i lt
  clear same bytes final held
  rv_run code
  refine .done ⟨rfl, ‹_›, ?_, ?_, ?_, ?_, ?_, ?_, total, ?_⟩
  all_goals dsimp only
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.GoSha256
