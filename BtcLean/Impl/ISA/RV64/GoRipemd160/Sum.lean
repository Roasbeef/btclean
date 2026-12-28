import BtcLean.Impl.ISA.RV64.GoRipemd160.SumPad

/-!
  # The Sum method of btcd's RIPEMD-160 digest on RV64

  Checked claims:
  * `leads_sum`: Sum writes the hash of the message to the empty slice of the
    caller, and returns it with 20 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.Core.ShortHash (chaining)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {n k : Nat}
  {msg : List UInt8}

set_option maxRecDepth 65536

private theorem moved_word (x : Word) : BitVec.truncate 32 (BitVec.setWidth 64
    (BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.setWidth 32 x) >>> 0))) =
      BitVec.truncate 32 x := by
  bv_decide

/-- Sum copies the chaining words. -/
theorem leads_state (call : SumCall p m r msg) (stage : SumFrame p m r u heap)
    (held : GoShortDigest.Stream .ripemd160 heap (r 2 - 128#64)
      (msg ++ Core.ShortHash.ripemd160.padding msg.length)) :
    Leads p lib ⟨2842688#64, u, heap⟩ fun t => t.pc = 2842818#64 ∧
      (t.regs 6 = r 2 - 156#64 ∧ t.regs 11 = r 2 - 176#64) ∧ SumFrame p m r t.regs t.mem ∧
        Core.ShortHash.ripemd160.unpack (chaining t.mem (r 2 - 156#64)) =
          Ripemd160.ripemd160 msg := by
  obtain ⟨link, stack, args, guard, room, digest, dst, -, -, stream, total, apart⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, size, cap, changes⟩ := stage
  have code := prog.methods .ripemd160Sum
  have hash := held.held.digest
  rw [show r 2 - 128#64 = r 2 + 18446744073709551488#64 from BitVec.sub_eq_add_neg _ _] at hash
  rv_run code 458
  refine .done ⟨rfl, ⟨?_, ?_⟩, ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals dsimp only
  rotate_left 9
  · refine Eq.trans (congrArg _ ?_) hash
    refine congrArg Array.ofFn (funext fun ⟨i, lt⟩ => congrArg UInt32.ofBitVec ?_)
    dsimp only
    interval_cases i <;> simp only [Tokenizer.word, Nat.reduceMul, readMemory, BitVec.add_zero,
      moved_word, addLiterals, BitVec.add_assoc]
  all_goals rv_fact

/-- Store one word of the hash and forget how. -/
local macro "rv_word " prog:ident code:ident flip:ident i:num bytes:ident changed:ident : tactic =>
  `(tactic|
  (rv_run $code 524
   all_goals try (rw [$flip:ident]; region)
   simp only [$flip:ident, addLiterals] at $prog:ident $code:ident ⊢
   generalize same : Btcd.RiscV.storeLE 1 (Btcd.RiscV.storeLE 1 (Btcd.RiscV.storeLE 1
     (Btcd.RiscV.storeLE 1 _ _ _) _ _) _ _) _ _ = next at *
   replace $bytes := GoShortDigest.words_next (h := .ripemd160) (i := $i) (heap := next) (by decide)
     $bytes (by rw [← same]; simp only [Tokenizer.word, Nat.reduceMul]; region)
     (by
       rw [← same]
       simp only [Tokenizer.word, Nat.reduceMul]
       refine GoShortDigest.slice_low ?_ ?_ ?_ ?_ <;>
         simp only [readMemory, BitVec.add_zero, BitVec.add_assoc, addLiterals])
   replace $changed := Changes.trans $changed (by rw [← same]; region : Changes _ _ next)
   clear same
   rv_run $code))

/-- The words of the state become the bytes of the hash. -/
theorem leads_bytes (call : SumCall p m r msg) (stage : SumFrame p m r u heap)
    (regs : u 6 = r 2 - 156#64 ∧ u 11 = r 2 - 176#64)
    (hash : Core.ShortHash.ripemd160.unpack (chaining heap (r 2 - 156#64)) =
      Ripemd160.ripemd160 msg) :
    Leads p lib ⟨2842818#64, u, heap⟩ fun t => t.pc = 2842890#64 ∧
      t.regs 11 = r 2 - 176#64 ∧ SumFrame p m r t.regs t.mem ∧
        slice t.mem (r 2 - 176#64) 20 = Ripemd160.ripemd160 msg := by
  obtain ⟨link, stack, args, guard, room, digest, dst, -, -, stream, total, apart⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, size, cap, changes⟩ := stage
  obtain ⟨u6, u11⟩ := regs
  have code := prog.methods .ripemd160Sum
  have flip (k : Word) : k + (r 2 + 18446744073709551440#64) =
      r 2 + (18446744073709551440#64 + k) := by
    rw [BitVec.add_comm, BitVec.add_assoc]
  rw [show r 2 - 156#64 = r 2 + 18446744073709551460#64 from BitVec.sub_eq_add_neg _ _] at hash
  have bytes : slice heap (r 2 - 176#64) (4 * 0) = (Core.ShortHash.ripemd160.unpack
    (chaining heap (r 2 + 18446744073709551460#64))).take (4 * 0) := rfl
  have changed : Changes [(r 2 - 176#64, 20)] heap heap := .refl
  rv_run code 524
  rv_run code
  rv_word prog code flip 0 bytes changed
  rv_word prog code flip 1 bytes changed
  rv_word prog code flip 2 bytes changed
  rv_word prog code flip 3 bytes changed
  rv_word prog code flip 4 bytes changed
  refine .done ⟨rfl, ?_, ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    (bytes.trans (List.take_of_length_le (Nat.le_refl 20))).trans hash⟩
  all_goals dsimp only
  all_goals rv_fact

/-- The state after the return. -/
abbrev Summed (m : Memory) (r : Nat → Word) (msg : List UInt8) : State → Prop :=
  GoReturned ⟨2842360#64, r, m⟩ (sums r) fun q out =>
    q 10 = r 11 ∧ q 11 = 20#64 ∧ q 12 = 20#64 ∧ slice out (r 11) 20 = Ripemd160.ripemd160 msg

/-- The hash goes to the slice of the caller. -/
theorem leads_append (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SumCall p m r msg) (stage : SumFrame p m r u heap)
    (u11 : u 11 = r 2 - 176#64)
    (bytes : slice heap (r 2 - 176#64) 20 = Ripemd160.ripemd160 msg) :
    Leads p lib ⟨2842890#64, u, heap⟩ (Summed m r msg) := by
  obtain ⟨link, stack, args, guard, room, digest, dst, -, -, stream, total, apart⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, size, cap, changes⟩ := stage
  have code := prog.methods .ripemd160Sum
  have area : Shown p.readable 1 (r 2 - 176#64, 20) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  rv_run code
  rv_run code
  have jump := prog.methods .ripemdMoveJump
  rv_run jump
  rv_go_call GoMove.leads_move (n := 20) (code := prog.move) (small := by decide)
    with q heap' moved same
  have done : slice heap' (r 11) 20 = Ripemd160.ripemd160 msg := by
    rw [← bytes]
    refine Eq.trans (Core.Sha.slice_congr fun i lt => same i lt) ?_
    exact Core.Sha.slice_changes (qs := [(r 2 - 24#64, 24)]) (by region) (by region)
  rv_run code
  rv_go_return
  exact ⟨trivial, trivial, trivial, done⟩

/-- Sum returns the hash of the message in the slice of the caller. -/
theorem leads_sum (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SumCall p m r msg) : Leads p lib ⟨2842360#64, r, m⟩ (Summed m r msg) := by
  obtain ⟨z, split⟩ := Nat.exists_eq_add_of_le (GoDigest.padSize_bounds msg.length).1
  refine (leads_copied prog call).bind fun ⟨_, u, h⟩ ⟨at_, regs, one, sum, held⟩ => ?_
  cases at_
  refine (leads_zeros keep call one regs sum held).bind
    fun ⟨_, u, h⟩ ⟨at_, regs, two, sum, held, zero⟩ => ?_
  cases at_
  refine (leads_mark keep call two regs sum held zero split.symm).bind
    fun ⟨_, u, h⟩ ⟨at_, three, sum, held⟩ => ?_
  cases at_
  refine (leads_length keep call three sum split.symm held).bind
    fun ⟨_, u, h⟩ ⟨at_, four, held⟩ => ?_
  cases at_
  refine (leads_state call four held).bind fun ⟨_, u, h⟩ ⟨at_, regs, five, hash⟩ => ?_
  cases at_
  refine (leads_bytes call five regs hash).bind fun ⟨_, u, h⟩ ⟨at_, u11, six, bytes⟩ => ?_
  cases at_
  exact leads_append keep call six u11 bytes

end BtcLean.Impl.ISA.RV64.GoRipemd160
