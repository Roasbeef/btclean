import BtcLean.Impl.ISA.RV64.GoSha256.SingleCall
import BtcLean.Impl.ISA.RV64.GoSha256.Sum

/-!
  # btcd's sha256.Sum256 on RV64

  Checked claims:
  * `leads_single`: Sum256 returns the hash of the bytes at A0 in the frame of
    its caller.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {n c : Nat}

set_option maxRecDepth 65536

/-- The state after the digest took the bytes. -/
structure SingleStage (p : Permissions) (m : Memory) (r : Nat → Word) (n : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer. -/
  top : u 2 = r 2 - 192#64
  /-- The goroutine. -/
  routine : u 27 = r 27
  /-- The saved return address. -/
  link : readLE heap (r 2 - 192#64) 8 = r 1
  /-- The digest covers the bytes. -/
  stream : ShaStream.At heap (r 2 - 120#64) (slice m (r 10) n)
  /-- The memory that differs. -/
  changes : Changes [(r 2 - 720#64, 720), (r 2 + 8#64, 56)] m heap

/-- A new digest takes the bytes. -/
theorem leads_taken (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SingleCall p m r n c) : Leads p lib ⟨1303808#64, r, m⟩ fun t =>
      t.pc = 1303982#64 ∧ SingleStage p m r n t.regs t.mem := by
  obtain ⟨link, stack, args, guard, flag, room, src, count, cap, fits, small, total,
    apart, spare⟩ := call
  have code := prog.methods .sha256Single
  have reset := prog.methods .sha256ResetJump
  have write := prog.methods .sha256WriteJump
  rv_run code
  refine leads_branch (fun _ => ?_) fun no =>
    absurd (room.large (k := 64) (by decide) (by decide)) no
  rv_run code 54
  refine (leads_clear (n := 4) (d := 5) (a := r 2 + 8#64)
    (exit := 1303900#64) rfl (by decide) (by decide) keep ?_).bind ?_
  · intro i lt heap same
    have code := code.frozen same
    rv_round code lt
  intro ⟨pc, q, h⟩ ⟨at_, regs, zeroed, zero, same⟩
  simp only [Nat.reduceMul] at at_ regs zeroed same
  subst at_ regs
  clear zero
  have prog := prog.frozen same
  have code := code.frozen same
  have reset := reset.frozen same
  have write := write.frozen same
  rv_run code
  rv_run reset
  rv_go_call leads_reset ‹_› ?_ ?_ (by simp only [↓readPut, readMemory]; decide)
    with q h₂ after empty
  have all : Changes [(r 2 - 720#64, 720), (r 2 + 8#64, 56)] m h₂ := by region
  rv_run code
  rv_run write
  rv_go_call leads_write (n := n) (c := c) (msg := []) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by rw [List.length_nil, Nat.zero_add]; omega, ?_, ?_⟩ with q h₃ last ⟨_, _, _, held⟩
  simp only [writes, ↓readPut, subLiteral, addLiterals, BitVec.add_assoc] at last
  rw [List.nil_append, Core.Sha.slice_changes all (by region),
    show r 2 + 18446744073709551496#64 = r 2 - 120#64 from
      (BitVec.sub_eq_add_neg (r 2) 120#64).symm] at held
  refine .done ⟨rfl, ‹_›, ?_, ?_, ?_, held, ?_⟩
  all_goals dsimp only
  all_goals rv_fact

set_option maxHeartbeats 1000000 in
-- Each round of the loop copies eight bytes one by one.
/-- The hash of the digest is copied to the frame of the caller. -/
theorem leads_finished (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SingleCall p m r n c) (stage : SingleStage p m r n u heap) :
    Leads p lib ⟨1303982#64, u, heap⟩ (GoReturned ⟨1303808#64, r, m⟩
      [(r 2 - 720#64, 720), (r 2 + 8#64, 56), (r 27 + 216#64, 1)] fun _ out =>
        slice out (r 2 + 8#64) 32 = Sha256.sha256 (slice m (r 10) n)) := by
  obtain ⟨link, stack, args, guard, flag, room, src, count, cap, fits, small, total,
    apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, stream, changes⟩ := stage
  have code := prog.methods .sha256Single
  have sum := prog.methods .sha256SumJump
  rv_run code 180
  refine (leads_clear (n := 4) (d := 11) (a := r 2 + 18446744073709551464#64)
    (exit := 1304026#64) rfl (by decide) (by decide) keep ?_).bind ?_
  · intro i lt heap same
    have code := code.frozen same
    rv_round code lt
  intro ⟨pc, q, h⟩ ⟨at_, regs, zeroed, zero, same⟩
  simp only [Nat.reduceMul] at at_ regs zeroed same
  subst at_ regs
  clear zero
  have prog := prog.frozen same
  have code := code.frozen same
  have sum := sum.frozen same
  have held := GoDigest.stream_changes stream zeroed (by region)
  rv_run code
  rv_run sum
  rv_go_call leads_sum (n := 0) (c := 32) (msg := slice m (r 10) n) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by rw [BitVec.sub_eq_add_neg] at held; exact held, by rw [Core.Sha.slice_length]; omega, ?_⟩
    with q h₂ after ⟨_, _, _, bytes⟩
  simp only [addLiterals, BitVec.add_assoc] at after bytes
  rv_run code 242
  refine (leads_duplicate (n := 4) (w := 5) (d := 7) (s := 8)
    (a := r 2 + 8#64) (b := r 2 + 18446744073709551464#64)
    (exit := 1304122#64) rfl rfl (by decide) (by decide) ?_ keep ?_).bind ?_
  · region
  · intro i lt x heap same
    have code := code.frozen same
    rv_round code lt
  intro ⟨pc, q, h₃⟩ ⟨at_, regs, copied, same, frozen⟩
  simp only [Nat.reduceMul] at at_ regs copied same
  obtain ⟨x, regs⟩ := regs
  subst at_ regs
  have code := code.frozen frozen
  rv_run code
  rv_go_return
  rw [← bytes]
  exact Core.Sha.slice_congr fun i lt => same i lt

/-- Sum256 returns the hash of the message. -/
theorem leads_single (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SingleCall p m r n c) : Leads p lib ⟨1303808#64, r, m⟩ (GoReturned ⟨1303808#64, r, m⟩
      [(r 2 - 720#64, 720), (r 2 + 8#64, 56), (r 27 + 216#64, 1)] fun _ out =>
        slice out (r 2 + 8#64) 32 = Sha256.sha256 (slice m (r 10) n)) := by
  refine (leads_taken prog keep call).bind fun ⟨_, u, h⟩ ⟨at_, stage⟩ => ?_
  cases at_
  exact leads_finished keep call stage

end BtcLean.Impl.ISA.RV64.GoSha256
