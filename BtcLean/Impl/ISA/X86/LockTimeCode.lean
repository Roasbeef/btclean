import BtcLean.Impl.ISA.X86.NipBlocks
import BtcLean.Impl.ISA.X86.TimeBlocks

/-!
  # The code of btcd's OP_CHECKLOCKTIMEVERIFY on x86-64

  Checked claims:
  * The function has the shape of a timelock opcode with the check of the
    Script rule.
-/

namespace BtcLean.Impl.ISA.X86.LockTime

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler (TimeWords lockPasses)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Timelock

set_option maxRecDepth 32768

/-- The address of the function. -/
local notation "here" => btcdAMD64OpCheckLockTimeVerifyBase

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {start first : Memory}
  {sp g link vm : Word} {depth cost i lock version sequence : Nat} {s : State} {n : Int}
  {l : Fields}

set_option hygiene false in
/-- End the comparison of two numbers of the same type. -/
macro (name := lockOrder) "x86_lock_order" : tactic => `(tactic| (
  rw [two]
  by_cases low : n ≤ lock
  · rw [ite_eq_right (by simpa using low)]
    go_step text 409 run []
    go_step text 409 run []
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl,
      ⟨?_, run.stack, run.thread, run.low, run.high⟩⟩
    rw [ite_eq_left (by omega), ite_eq_left low]
  · rw [ite_eq_left (by simpa using low)]
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl,
      ⟨?_, run.stack, run.thread, run.low, run.high⟩⟩
    rw [ite_eq_left (by omega), ite_eq_right low]
    rfl))

/-- The comparison of the number with the lock time of the transaction. -/
theorem order (code : Linked p I start (here, btcdAMD64OpCheckLockTimeVerify)) (user : Canonical p)
    (h : Kept p H layout sp g depth I start first [(112, 8, vm), (72, 8, link)] cost s.mem)
    (run : Runs (here + word 197) sp g s) (fine : s.regs 3 = 0)
    (value : s.regs 0 = BitVec.ofInt 64 n) (small : n.natAbs < 2 ^ 39) (high : 0 ≤ n)
    (words : TimeWords p s.mem vm i lock version sequence) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ u.regs 1 = vm ∧ Runs (here +
      (if (lock < 500000000 ∧ n < 500000000) ∨ (500000000 ≤ lock ∧ 500000000 ≤ n) then
        (if n ≤ lock then word 409 else word 278) else word 342)) sp g u := by
  have own : readLE s.mem (sp + 112) 8 = vm := h.holds (112, 8, vm) (by field_mem)
  have ten : (BitVec.ofInt 64 n).toInt = n := by
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  have two : (word lock).toInt = lock := by
    have := words.lock.2.2
    rw [word, ← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  have five : BitVec.toInt (500000000 : Word) = 500000000 := by decide
  x86_time_block
  go_step text run [fine]
  rw [ite_eq_right (by decide)]
  go_step text run [value, ten]
  rw [ite_eq_right (by simpa using high)]
  go_step text run [own, read_half, value]
  refine ⟨h.get user 112 8 (by decide), user.read words.lock.1.2, ?_⟩
  rw [words.lock.2.1, two, five]
  by_cases early : (500000000 : Int) ≤ lock
  · rw [ite_eq_left (by simpa using early)]
    go_step text run [value, ten, five]
    by_cases late : n < 500000000
    · rw [ite_eq_left (by simpa using late)]
      refine ⟨by dsimp only; decide, _, .refl, rfl, rfl,
        ⟨?_, run.stack, run.thread, run.low, run.high⟩⟩
      rw [ite_eq_right (by omega)]
      rfl
    rw [ite_eq_right (by simpa using late)]
    go_step text run [value, ten]
    x86_lock_order
  · rw [ite_eq_right (by simpa using early)]
    go_step text run [value, ten, five]
    by_cases late : n < 500000000
    · rw [ite_eq_left (by simpa using late)]
      go_step text run [value, ten]
      x86_lock_order
    rw [ite_eq_right (by simpa using late)]
    go_step text run [value, two, five]
    rw [ite_eq_left (by simpa using early)]
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl,
      ⟨?_, run.stack, run.thread, run.low, run.high⟩⟩
    rw [ite_eq_right (by omega)]
    rfl

/-- The test of the sequence number of the input. -/
theorem tail (code : Linked p I start (here, btcdAMD64OpCheckLockTimeVerify)) (user : Canonical p)
    (h : Kept p H layout sp g depth I start first l cost s.mem)
    (run : Runs (here + word 409) sp g s) (one : s.regs 1 = vm)
    (words : TimeWords p s.mem vm i lock version sequence) :
    CheckedArrives p s fun u => u.mem = s.mem ∧
      Runs (here + (if sequence = 0xffffffff then word 440 else word 503)) sp g u := by
  x86_time_block
  go_step text run [one, words.index.2]
  refine ⟨user.read words.count.1.2, user.read words.index.1.2, ?_⟩
  rw [ite_eq_right (by
    have := words.count.2
    simpa [word, Nat.mod_eq_of_lt (this.trans (BitVec.isLt _))] using this)]
  go_step text run [one, words.index.2, read_half]
  rw [Nip.octuple]
  refine ⟨user.read words.table.2, user.read words.entry.2, user.read words.sequence.1.2, ?_⟩
  change CheckedArrives p ⟨if (!readLE s.mem (Spend.TxRead.entry s.mem (vm + 16) i + 88) 4 == _) =
    true then _ else _, _, _, _, _⟩ _
  rw [words.sequence.2.1]
  have small := words.sequence.2.2
  by_cases last : sequence = 0xffffffff
  · subst last
    rw [ite_eq_right (by decide)]
    exact ⟨by dsimp only; decide, _, .refl, rfl,
      ⟨rfl, run.stack, run.thread, run.low, run.high⟩⟩
  · rw [ite_eq_left (by
      rw [Bool.not_eq_true', beq_eq_false_iff_ne]
      intro same
      have := congrArg BitVec.toNat same
      rw [word, BitVec.toNat_ofNat, show (BitVec.zeroExtend 64
        (BitVec.truncate 32 (-1 : Word))).toNat = 0xffffffff by decide] at this
      omega)]
    refine ⟨by dsimp only; decide, _, .refl, rfl,
      ⟨?_, run.stack, run.thread, run.low, run.high⟩⟩
    rw [ite_eq_right last]
    rfl

/-- The errors come back to these offsets and are returned. -/
theorem back (code : Linked p I start (here, btcdAMD64OpCheckLockTimeVerify)) (user : Canonical p)
    {e : Nat} (exit : e ∈ [138, 325, 389, 487, 569])
    (h : Kept p H layout sp g depth I start first l cost s.mem) (home : (72, 8, link) ∈ l)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + word e) sp g s) :
    Leaves p sp g link (· ≠ 0) s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at exit
  rcases exit with rfl | rfl | rfl | rfl | rfl <;> x86_time_back

/-- Each failed comparison makes an error. -/
theorem fails (code : Linked p I start (here, btcdAMD64OpCheckLockTimeVerify)) (user : Canonical p)
    (h : Kept p H layout sp g depth I start first [(112, 8, vm), (72, 8, link)] cost s.mem)
    (deep : 8 ≤ depth) {o : Nat} (at_ : o ∈ [278, 342, 440]) (run : Runs (here + word o) sp g s) :
    Refuses p H I start here [325, 389, 487, 569] sp g link depth cost first s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at at_
  rcases at_ with rfl | rfl | rfl
  · x86_time_block
    x86_time_error 57 87 325
  · x86_time_block
    x86_time_error 57 25 389
  · x86_time_block
    x86_time_error 57 30 487

/-- The code of OP_CHECKLOCKTIMEVERIFY. -/
theorem code (code : Linked p I start (here, btcdAMD64OpCheckLockTimeVerify)) (user : Canonical p) :
    TimeCode p H I start here 8 lockPasses 606 [325, 389, 487, 569] where
  opens := by x86_time_opens 3
  skip := by x86_time_skip
  keep := by x86_time_keep
  empty := by x86_time_empty
  peek := by x86_time_peek
  bad := by x86_time_bad
  negative := by x86_time_negative 18 569
  accept := by
    intro sp g link vm depth cost i lock version sequence first s n h canonical run fine value small
      high words pass
    simp only [lockPasses, decide_eq_true_eq] at pass
    refine arrives_bind (order code user h run fine value small high words)
      fun t ⟨mem, one, run⟩ => ?_
    rw [ite_eq_left pass.1, ite_eq_left pass.2.1] at run
    rw [← mem] at h words
    refine arrives_bind (tail code user h run one words) fun u ⟨mem', run⟩ => ?_
    rw [ite_eq_right pass.2.2] at run
    rw [← mem'] at h
    rw [← mem, ← mem']
    clear mem mem' words one
    have ret : readLE u.mem (sp + 72#64) 8 = link := h.holds (72, 8, link) (by field_mem)
    x86_time_block
    x86_time_return
  refuse := by
    intro sp g link vm depth cost i lock version sequence first s n h deep run fine value small
      high words pass
    simp only [lockPasses, decide_eq_false_iff_not] at pass
    refine arrives_bind (order code user h run fine value small high words)
      fun t ⟨mem, one, run⟩ => ?_
    rw [← mem] at h words
    split at run
    · split at run
      · refine arrives_bind (tail code user h run one words) fun u ⟨mem', run⟩ => ?_
        rw [ite_eq_left (by tauto)] at run
        exact fails code user (mem' ▸ h) deep (by decide) run
      · exact fails code user h deep (by decide) run
    · exact fails code user h deep (by decide) run
  refused := fun exit h home canonical run => back code user exit h home canonical run
  canonical := by decide

end BtcLean.Impl.ISA.X86.LockTime
