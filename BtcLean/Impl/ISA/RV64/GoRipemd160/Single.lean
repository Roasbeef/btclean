import BtcLean.Impl.ISA.RV64.GoRipemd160.SingleCall
import BtcLean.Impl.ISA.RV64.GoRipemd160.Sum

/-!
  # btcd's Ripemd160 on RV64

  Checked claims:
  * `leads_single`: Ripemd160 returns the hash of the bytes at A0 in the frame of its
    caller.
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {n c : Nat}
  {msg : List UInt8}

set_option maxRecDepth 65536

/-- The state after the entry of Ripemd160. -/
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
  changes : Changes [(r 2 - 600#64, 600), (r 2 + 8#64, 32)] m heap

/-- The function clears the bytes of the result. -/
theorem leads_blank (prog : Program p m) (call : SingleCall p m r n c) :
    Leads p lib ⟨2892456#64, r, m⟩ fun t => t.pc = 2892584#64 ∧
      (t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12) ∧
        SingleStage p m r t.regs t.mem := by
  obtain ⟨link, stack, args, guard, room, src, count, cap, fits, small, total, apart, spare⟩ := call
  have code := prog.methods .ripemd160Single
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
    Leads p lib ⟨2892584#64, u, heap⟩ fun t => t.pc = 2892698#64 ∧
      (t.regs 5 = r 2 - 104#64 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12) ∧
        SingleStage p m r t.regs t.mem ∧
          GoShortDigest.Stream .ripemd160 t.mem (r 2 - 104#64) [] := by
  obtain ⟨link, stack, args, guard, room, src, count, cap, fits, small, total, apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, changes⟩ := stage
  obtain ⟨u10, u11, u12⟩ := regs
  have code := prog.methods .ripemd160Single
  rv_run code 242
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
    (empty : GoShortDigest.Stream .ripemd160 heap (r 2 - 104#64) [])
    (regs : u 5 = r 2 - 104#64 ∧ u 10 = r 10 ∧ u 11 = r 11 ∧ u 12 = r 12) :
    Leads p lib ⟨2892698#64, u, heap⟩ fun t =>
      t.pc = 2892710#64 ∧ SingleStage p m r t.regs t.mem ∧
        GoShortDigest.Stream .ripemd160 t.mem (r 2 - 104#64) (slice m (r 10) n) := by
  obtain ⟨link, stack, args, guard, room, src, count, cap, fits, small, total, apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, changes⟩ := stage
  obtain ⟨u5, u10, u11, u12⟩ := regs
  have code := prog.methods .ripemd160Single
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

/-- The hash of the digest goes to a local array. -/
theorem leads_local (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SingleCall p m r n c) (stage : SingleStage p m r u heap)
    (held : GoShortDigest.Stream .ripemd160 heap (r 2 - 104#64) msg)
    (total : msg.length + 72 < 2 ^ 63) :
    Leads p lib ⟨2892710#64, u, heap⟩ fun t =>
      t.pc = 2892802#64 ∧ SingleStage p m r t.regs t.mem ∧
        slice t.mem (r 2 - 124#64) 20 = Ripemd160.ripemd160 msg := by
  obtain ⟨link, stack, args, guard, room, src, count, cap, fits, small, -, apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, changes⟩ := stage
  have code := prog.methods .ripemd160Single
  rv_run code 342
  generalize same : Btcd.RiscV.storeLE 1 _ _ _ = next at *
  have moved : Changes [(r 2 - 124#64, 20)] heap next := by
    rw [← same]
    region
  clear same
  replace held : GoShortDigest.Stream .ripemd160 next (r 2 + 18446744073709551512#64) msg := by
    rw [show r 2 - 104#64 = r 2 + 18446744073709551512#64 from BitVec.sub_eq_add_neg _ _] at held
    exact held.changes moved (by region)
  have area : Owned p.readable p.writable 1 (r 2 + 18446744073709551492#64, 20) :=
    ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
  rv_run code
  rv_go_call leads_sum (msg := msg) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, total, ?_⟩ with q h after ⟨-, -, -, bytes⟩
  simp only [sums, ↓readPut, subLiteral, addLiterals, BitVec.add_assoc] at after bytes
  rw [show r 2 + 18446744073709551492#64 = r 2 - 124#64 from
    (BitVec.sub_eq_add_neg (r 2) 124#64).symm] at bytes
  refine .done ⟨rfl, ⟨‹_›, ?_, ?_, ?_, ?_⟩, bytes⟩
  all_goals dsimp only
  all_goals rv_fact

/-- The hash goes to the frame of the caller. -/
theorem leads_placed (call : SingleCall p m r n c) (stage : SingleStage p m r u heap)
    (bytes : slice heap (r 2 - 124#64) 20 = Ripemd160.ripemd160 msg) :
    Leads p lib ⟨2892802#64, u, heap⟩ (GoReturned ⟨2892456#64, r, m⟩
      [(r 2 - 600#64, 600), (r 2 + 8#64, 32)] fun _ out =>
        slice out (r 2 + 8#64) 20 = Ripemd160.ripemd160 msg) := by
  obtain ⟨link, stack, args, guard, room, src, count, cap, fits, small, -, apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, changes⟩ := stage
  have code := prog.methods .ripemd160Single
  rv_run code
  rv_go_return
  rw [← bytes, show r 2 - 124#64 = r 2 + 18446744073709551492#64 from BitVec.sub_eq_add_neg _ _]
  refine GoShortDigest.slice_bytes fun i lt => ?_
  interval_cases i <;> simp only [readMemory, BitVec.add_zero, addLiterals, BitVec.add_assoc] <;>
    first | simp only [loaded_again] | simp only [loaded_first]

/-- Ripemd160 returns the hash of the message. -/
theorem leads_single (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SingleCall p m r n c) : Leads p lib ⟨2892456#64, r, m⟩ (GoReturned ⟨2892456#64, r, m⟩
      [(r 2 - 600#64, 600), (r 2 + 8#64, 32)] fun _ out =>
        slice out (r 2 + 8#64) 20 = Ripemd160.ripemd160 (slice m (r 10) n)) := by
  refine (leads_blank prog call).bind fun ⟨_, u, h⟩ ⟨at_, regs, one⟩ => ?_
  cases at_
  refine (leads_fresh call one regs).bind fun ⟨_, u, h⟩ ⟨at_, regs, two, held⟩ => ?_
  cases at_
  refine (leads_taken keep call two held regs).bind fun ⟨_, u, h⟩ ⟨at_, three, held⟩ => ?_
  cases at_
  have total := call.total
  rw [← Core.Sha.slice_length m (r 10) n] at total
  refine (leads_local keep call three held total).bind fun ⟨_, u, h⟩ ⟨at_, four, bytes⟩ => ?_
  cases at_
  exact leads_placed call four bytes

end BtcLean.Impl.ISA.RV64.GoRipemd160
