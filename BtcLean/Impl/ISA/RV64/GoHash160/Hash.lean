import BtcLean.Crypto.Hash160
import BtcLean.Impl.ISA.RV64.GoHash160.Stage
import BtcLean.Impl.ISA.RV64.GoRipemd160.Single
import BtcLean.Impl.ISA.RV64.GoSha256.Single

/-!
  # btcd's Hash160 on RV64

  Checked claims:
  * `leads_hash160`: Hash160 returns RIPEMD-160 of SHA-256 of the bytes at A0 in the frame
    of its caller.
-/

namespace BtcLean.Impl.ISA.RV64.GoHash160

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {n c : Nat}
  {msg : List UInt8}

set_option maxRecDepth 65536

/-- The bytes go to SHA-256. -/
theorem leads_sha (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem) (call : Call p m r n c) :
    Leads p lib ⟨2892984#64, r, m⟩ fun t => t.pc = 2893112#64 ∧ Stage p m r t.regs t.mem ∧
      slice t.mem (r 2 - 112#64) 32 = Sha256.sha256 (slice m (r 10) n) := by
  obtain ⟨link, stack, args, guard, flag, room, src, count, cap, fits, small, total,
    apart, spare⟩ := call
  have code := prog.code .hash160Single
  rv_run code
  refine leads_branch (fun _ => ?_) fun no => absurd (room.small (by decide)) no
  rv_run code
  have jump := ‹Program p _›.code .sha256SingleJump
  rv_run jump
  generalize same : Btcd.RiscV.storeLE 1 _ _ _ = next at *
  have saved : readLE next (r 2 + 18446744073709551496#64) 8 = r 1 := by rw [← same]; rv_fact
  have moved : Changes [(r 2 - 840#64, 840), (r 2 + 8#64, 32)] m next := by
    rw [← same]
    region
  clear same
  rv_go_call GoSha256.leads_single (n := n) (c := c) (‹Program p _›.sha) keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fits, small, total, ?_, ?_⟩ with q h after bytes
  simp only [addLiterals, BitVec.add_assoc] at after bytes
  rw [Core.Sha.slice_changes moved (by region),
    show r 2 + 18446744073709551504#64 = r 2 - 112#64 from
      (BitVec.sub_eq_add_neg (r 2) 112#64).symm] at bytes
  refine .done ⟨rfl, ⟨‹_›, ?_, ?_, ?_, ?_⟩, bytes⟩
  all_goals dsimp only
  all_goals rv_fact

/-- The hash goes to RIPEMD-160. -/
theorem leads_ripemd (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : Call p m r n c) (stage : Stage p m r u heap)
    (bytes : slice heap (r 2 - 112#64) 32 = Sha256.sha256 msg) :
    Leads p lib ⟨2893112#64, u, heap⟩ fun t => t.pc = 2893206#64 ∧ Stage p m r t.regs t.mem ∧
      slice t.mem (r 2 - 112#64) 20 = Hash160.hash160 msg := by
  obtain ⟨link, stack, args, guard, flag, room, src, count, cap, fits, small, total,
    apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, changes⟩ := stage
  have code := prog.code .hash160Single
  rv_run code
  rw [ite_eq_right fun same => absurd ((BitVec.add_right_inj _).mp same) (by decide)]
  rv_run code
  rw [ite_eq_right fun same => absurd ((BitVec.add_right_inj _).mp same) (by decide)]
  rv_run code
  rw [ite_eq_right fun same => absurd ((BitVec.add_right_inj _).mp same) (by decide)]
  rv_run code
  generalize same : Btcd.RiscV.storeLE 1 _ _ _ = next at *
  have copied : slice next (r 2 + 18446744073709551564#64) 32 = Sha256.sha256 msg := by
    rw [← bytes, show r 2 - 112#64 = r 2 + 18446744073709551504#64 from
      BitVec.sub_eq_add_neg _ _, ← same]
    refine GoShortDigest.slice_bytes fun i lt => ?_
    interval_cases i <;> simp only [readMemory, BitVec.add_zero, addLiterals, BitVec.add_assoc] <;>
      first | simp only [loaded_again] | simp only [loaded_first]
  have moved : Changes [(r 2 - 840#64, 840), (r 2 + 8#64, 32)] heap next := by
    rw [← same]
    region
  replace ra : readLE next (r 2 + 18446744073709551496#64) 8 = r 1 := by
    rw [← ra, show r 2 - 120#64 = r 2 + 18446744073709551496#64 from
      BitVec.sub_eq_add_neg _ _, ← same]
    simp only [readMemory]
  clear same
  rv_run code
  have area : Shown p.readable 1 (r 2 + 18446744073709551564#64, 32) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  rv_go_call GoRipemd160.leads_single (n := 32) (c := 32) (‹Program p _›.ripemd) keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, by decide, by decide, ?_, ?_⟩ with q h after bytes
  rw [copied, show r 2 - 120#64 + 8#64 = r 2 - 112#64 by bv_omega] at bytes
  refine .done ⟨rfl, ⟨‹_›, ?_, ?_, ?_, ?_⟩, bytes⟩
  all_goals dsimp only
  all_goals rv_fact

/-- The hash goes to a local array. -/
theorem leads_local (call : Call p m r n c) (stage : Stage p m r u heap)
    (bytes : slice heap (r 2 - 112#64) 20 = Hash160.hash160 msg) :
    Leads p lib ⟨2893206#64, u, heap⟩ fun t => t.pc = 2893374#64 ∧ t.regs 6 = r 2 - 20#64 ∧
      Stage p m r t.regs t.mem ∧ slice t.mem (r 2 - 20#64) 20 = Hash160.hash160 msg := by
  obtain ⟨link, stack, args, guard, flag, room, src, count, cap, fits, small, total,
    apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, changes⟩ := stage
  have code := prog.code .hash160Single
  rv_run code 390
  refine .done ⟨rfl, ?_, ⟨‹_›, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals dsimp only
  rotate_right 1
  · rw [← bytes, show r 2 - 112#64 = r 2 + 18446744073709551504#64 from BitVec.sub_eq_add_neg _ _,
      show r 2 - 20#64 = r 2 + 18446744073709551596#64 from BitVec.sub_eq_add_neg _ _]
    refine GoShortDigest.slice_bytes fun i lt => ?_
    interval_cases i <;> simp only [readMemory, BitVec.add_zero, addLiterals, BitVec.add_assoc] <;>
      first | simp only [loaded_again] | simp only [loaded_first]
  all_goals rv_fact

/-- The hash goes to the frame of the caller. -/
theorem leads_placed (call : Call p m r n c) (stage : Stage p m r u heap)
    (from_ : u 6 = r 2 - 20#64)
    (bytes : slice heap (r 2 - 20#64) 20 = Hash160.hash160 msg) :
    Leads p lib ⟨2893374#64, u, heap⟩ (GoReturned ⟨2892984#64, r, m⟩
      [(r 2 - 840#64, 840), (r 2 + 8#64, 32), (r 27 + 216#64, 1)] fun _ out =>
        slice out (r 2 + 8#64) 20 = Hash160.hash160 msg) := by
  obtain ⟨link, stack, args, guard, flag, room, src, count, cap, fits, small, total,
    apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, changes⟩ := stage
  have code := prog.code .hash160Single
  rv_run code
  rv_go_return
  rw [← bytes, show r 2 - 20#64 = r 2 + 18446744073709551596#64 from BitVec.sub_eq_add_neg _ _]
  refine GoShortDigest.slice_bytes fun i lt => ?_
  interval_cases i <;> simp only [readMemory, BitVec.add_zero, addLiterals, BitVec.add_assoc] <;>
    first | simp only [loaded_again] | simp only [loaded_first]

/-- Hash160 returns the hash of the message. -/
theorem leads_hash160 (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem) (call : Call p m r n c) :
    Leads p lib ⟨2892984#64, r, m⟩ (GoReturned ⟨2892984#64, r, m⟩
      [(r 2 - 840#64, 840), (r 2 + 8#64, 32), (r 27 + 216#64, 1)] fun _ out =>
        slice out (r 2 + 8#64) 20 = Hash160.hash160 (slice m (r 10) n)) := by
  refine (leads_sha prog keep call).bind fun ⟨_, u, h⟩ ⟨at_, one, bytes⟩ => ?_
  cases at_
  refine (leads_ripemd keep call one bytes).bind fun ⟨_, u, h⟩ ⟨at_, two, bytes⟩ => ?_
  cases at_
  refine (leads_local call two bytes).bind fun ⟨_, u, h⟩ ⟨at_, src, three, bytes⟩ => ?_
  cases at_
  exact leads_placed call three src bytes

end BtcLean.Impl.ISA.RV64.GoHash160
