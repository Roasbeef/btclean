import BtcLean.Impl.ISA.RV64.GoSha1.Digest
import BtcLean.Impl.ISA.RV64.GoSha1.SingleCall

/-!
  # btcd's sha1.Sum on RV64

  Checked claims:
  * `leads_single`: Sum returns the hash of the bytes at A0 in the frame of its
    caller.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {n c : Nat}
  {msg : List UInt8}

set_option maxRecDepth 65536

/-- The state after the entry of Sum. -/
structure SingleStage (p : Permissions) (m : Memory) (r : Nat → Word) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer. -/
  top : u 2 = r 2 - 168#64
  /-- The goroutine. -/
  routine : u 27 = r 27
  /-- The saved return address. -/
  link : readLE heap (r 2 - 168#64) 8 = r 1
  /-- The memory that differs. -/
  changes : Changes [(r 2 - 464#64, 464), (r 2 + 8#64, 32)] m heap

/-- The function clears the bytes of the result. -/
theorem leads_blank (prog : Program p m) (call : SingleCall p m r n c) :
    Leads p lib ⟨1363216#64, r, m⟩ fun t => t.pc = 1363344#64 ∧
      (t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12) ∧
        SingleStage p m r t.regs t.mem := by
  obtain ⟨link, stack, args, guard, room, src, count, cap, fits, small, total, apart, spare⟩ := call
  have code := prog.methods .sha1Single
  rv_run code
  refine leads_branch (fun _ => ?_) fun no =>
    absurd (room.large (k := 40) (by decide) (by decide)) no
  rv_run code 128
  refine .done ⟨rfl, ⟨?_, ?_, ?_⟩, ‹_›, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  all_goals rv_fact

/-- The function makes a new digest. -/
theorem leads_fresh (call : SingleCall p m r n c) (stage : SingleStage p m r u heap)
    (regs : u 10 = r 10 ∧ u 11 = r 11 ∧ u 12 = r 12) :
    Leads p lib ⟨1363344#64, u, heap⟩ fun t => t.pc = 1363494#64 ∧
      (t.regs 5 = r 2 - 104#64 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12) ∧
        SingleStage p m r t.regs t.mem ∧
          GoShortDigest.Stream .sha1 t.mem (r 2 - 104#64) [] := by
  obtain ⟨link, stack, args, guard, room, src, count, cap, fits, small, total, apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, changes⟩ := stage
  obtain ⟨u10, u11, u12⟩ := regs
  have code := prog.methods .sha1Single
  have flag : Shown p.readable 1 (11188723#64, 1) := prog.flag
  have off : readLE heap 11188723#64 1 = 0#64 := prog.off
  rv_run code
  rv_run code 278
  refine .done ⟨rfl, ⟨?_, ?_, ?_, ?_⟩, ⟨‹_›, ?_, ?_, ?_, ?_⟩, .initial fun i lt => ?_, ?_, ?_⟩
  all_goals dsimp only
  rotate_left 8
  · interval_cases i <;> simp only [Tokenizer.word, readMemory] <;> rfl
  · simp only [readMemory]
    rfl
  · simp only [readMemory]
    rfl
  all_goals rv_fact

/-- The digest takes the bytes. -/
theorem leads_taken (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SingleCall p m r n c) (stage : SingleStage p m r u heap)
    (empty : GoShortDigest.Stream .sha1 heap (r 2 - 104#64) [])
    (regs : u 5 = r 2 - 104#64 ∧ u 10 = r 10 ∧ u 11 = r 11 ∧ u 12 = r 12) :
    Leads p lib ⟨1363494#64, u, heap⟩ fun t =>
      t.pc = 1363506#64 ∧ SingleStage p m r t.regs t.mem ∧
        GoShortDigest.Stream .sha1 t.mem (r 2 - 104#64) (slice m (r 10) n) := by
  obtain ⟨link, stack, args, guard, room, src, count, cap, fits, small, total, apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, changes⟩ := stage
  obtain ⟨u5, u10, u11, u12⟩ := regs
  have code := prog.methods .sha1Single
  have none : ([] : List UInt8).length + n < 2 ^ 63 := by
    rw [List.length_nil]
    omega
  rv_run code
  rv_go_call leads_write (n := n) (c := c) (msg := []) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by rw [BitVec.sub_eq_add_neg] at empty; exact empty, none, ?_, ?_⟩
    with q h₃ last ⟨_, _, _, held⟩
  simp only [writes, ↓readPut, subLiteral, addLiterals, BitVec.add_assoc] at last
  rw [List.nil_append, Core.Sha.slice_changes changes (by region),
    show r 2 + 18446744073709551512#64 = r 2 - 104#64 from
      (BitVec.sub_eq_add_neg (r 2) 104#64).symm] at held
  refine .done ⟨rfl, ⟨‹_›, ?_, ?_, ?_, ?_⟩, held⟩
  all_goals dsimp only
  all_goals rv_fact

/-- The hash of the digest is copied to a local variable. -/
theorem leads_local (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SingleCall p m r n c) (stage : SingleStage p m r u heap)
    (held : GoShortDigest.Stream .sha1 heap (r 2 - 104#64) msg) (total : msg.length + 72 < 2 ^ 63) :
    Leads p lib ⟨1363506#64, u, heap⟩ fun t =>
      t.pc = 1363680#64 ∧ t.regs 6 = r 2 - 124#64 ∧ SingleStage p m r t.regs t.mem ∧
        slice t.mem (r 2 - 124#64) 20 = Sha1.sha1 msg := by
  obtain ⟨link, stack, args, guard, room, src, count, cap, fits, small, -, apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, changes⟩ := stage
  have code := prog.methods .sha1Single
  rv_run code
  rv_go_call leads_digest (msg := msg) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_,
      by rw [BitVec.sub_eq_add_neg] at held; exact held, total, ?_⟩ with q h after bytes
  simp only [sums, ↓readPut, subLiteral, addLiterals, BitVec.add_assoc] at after bytes
  rv_run code 464
  refine .done ⟨rfl, ?_, ⟨‹_›, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals dsimp only
  rotate_left 5
  · rw [← bytes, BitVec.sub_eq_add_neg (r 2) 124#64]
    refine GoShortDigest.slice_bytes fun i lt => ?_
    interval_cases i <;> simp only [readMemory, BitVec.add_zero, addLiterals, BitVec.add_assoc] <;>
      first | simp only [loaded_again] | simp only [loaded_first]
  all_goals rv_fact

/-- The hash goes to the frame of the caller. -/
theorem leads_placed (call : SingleCall p m r n c) (stage : SingleStage p m r u heap)
    (u6 : u 6 = r 2 - 124#64) (bytes : slice heap (r 2 - 124#64) 20 = Sha1.sha1 msg) :
    Leads p lib ⟨1363680#64, u, heap⟩ (GoReturned ⟨1363216#64, r, m⟩
      [(r 2 - 464#64, 464), (r 2 + 8#64, 32)] fun _ out =>
        slice out (r 2 + 8#64) 20 = Sha1.sha1 msg) := by
  obtain ⟨link, stack, args, guard, room, src, count, cap, fits, small, -, apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, changes⟩ := stage
  have code := prog.methods .sha1Single
  rv_run code
  rv_go_return
  rw [← bytes, show r 2 - 124#64 = r 2 + 18446744073709551492#64 from BitVec.sub_eq_add_neg _ _]
  refine GoShortDigest.slice_bytes fun i lt => ?_
  interval_cases i <;> simp only [readMemory, BitVec.add_zero, addLiterals, BitVec.add_assoc] <;>
    first | simp only [loaded_again] | simp only [loaded_first]

/-- Sum returns the hash of the message. -/
theorem leads_single (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SingleCall p m r n c) : Leads p lib ⟨1363216#64, r, m⟩ (GoReturned ⟨1363216#64, r, m⟩
      [(r 2 - 464#64, 464), (r 2 + 8#64, 32)] fun _ out =>
        slice out (r 2 + 8#64) 20 = Sha1.sha1 (slice m (r 10) n)) := by
  refine (leads_blank prog call).bind fun ⟨_, u, h⟩ ⟨at_, regs, one⟩ => ?_
  cases at_
  refine (leads_fresh call one regs).bind fun ⟨_, u, h⟩ ⟨at_, regs, two, held⟩ => ?_
  cases at_
  refine (leads_taken keep call two held regs).bind fun ⟨_, u, h⟩ ⟨at_, three, held⟩ => ?_
  cases at_
  have total := call.total
  rw [← Core.Sha.slice_length m (r 10) n] at total
  refine (leads_local keep call three held total).bind fun ⟨_, u, h⟩ ⟨at_, u6, four, bytes⟩ => ?_
  cases at_
  exact leads_placed call four u6 bytes

end BtcLean.Impl.ISA.RV64.GoSha1
