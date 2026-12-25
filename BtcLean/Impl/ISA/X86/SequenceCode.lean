import BtcLean.Impl.ISA.X86.NipBlocks
import BtcLean.Impl.ISA.X86.TimeBlocks

/-!
  # The code of btcd's OP_CHECKSEQUENCEVERIFY on x86-64

  Checked claims:
  * The function has the shape of a timelock opcode with the check of the
    Script rule.
-/

namespace BtcLean.Impl.ISA.X86.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler (TimeWords sequencePasses)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Timelock

set_option maxRecDepth 32768


/-- The address of the function. -/
local notation "here" => btcdAMD64OpCheckSequenceVerifyBase

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {start first : Memory}
  {sp g link vm : Word} {depth cost i lock version sequence : Nat} {s : State} {n : Int}
  {l : Fields}

set_option hygiene false in
/-- End the comparison of two numbers of the same type. -/
macro (name := sequenceOrder) "x86_sequence_order" : tactic => `(tactic| (
  by_cases low : b ≤ a
  · rw [ite_eq_right (by simpa using low)]
    refine ⟨by dsimp only; decide, _, .refl, rfl,
      ⟨?_, run.stack, run.thread, run.low, run.high⟩⟩
    rw [ite_eq_left (by omega), ite_eq_left low]
  · rw [ite_eq_left (by simpa using low)]
    refine ⟨by dsimp only; decide, _, .refl, rfl,
      ⟨?_, run.stack, run.thread, run.low, run.high⟩⟩
    rw [ite_eq_left (by omega), ite_eq_right low]
    rfl))

/-- The comparison of the number with the sequence number of the input. -/
theorem order (code : Linked p I start (here, btcdAMD64OpCheckSequenceVerify)) (user : Canonical p)
    (h : Kept p H layout sp g depth I start first [(112, 8, vm), (72, 8, link)] cost s.mem)
    (run : Runs (here + word 197) sp g s) (fine : s.regs 3 = 0)
    (value : s.regs 0 = BitVec.ofInt 64 n) (small : n.natAbs < 2 ^ 39) (high : 0 ≤ n)
    (words : TimeWords p s.mem vm i lock version sequence) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here +
      (if n.toNat.testBit 31 then word 599 else if version < 2 then word 536 else
        if sequence.testBit 31 then word 473 else
        if (sequence &&& 0x40ffff < 0x400000 ∧ n.toNat &&& 0x40ffff < 0x400000) ∨
          (0x400000 ≤ sequence &&& 0x40ffff ∧ 0x400000 ≤ n.toNat &&& 0x40ffff) then
          (if n.toNat &&& 0x40ffff ≤ sequence &&& 0x40ffff then word 342 else word 348)
        else word 407)) sp g u := by
  have own : readLE s.mem (sp + 112) 8 = vm := h.holds (112, 8, vm) (by field_mem)
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le high
  rw [Int.toNat_natCast]
  replace small : k < 2 ^ 39 := by omega
  have ten : s.regs 0 = word k := by rw [value, word, BitVec.ofInt_natCast]
  have pos : (word k).toInt = k := by
    rw [word, ← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  x86_time_block
  go_step text run [fine]
  rw [ite_eq_right (by decide)]
  go_step text run [ten, pos]
  rw [ite_eq_right (by simp)]
  go_step text run [ten]
  rw [word_bit _ _ (by decide)]
  by_cases off : k.testBit 31 = true
  · rw [ite_eq_left off, ite_eq_left off]
    exact ⟨by dsimp only; decide, _, .refl, rfl,
      ⟨rfl, run.stack, run.thread, run.low, run.high⟩⟩
  rw [ite_eq_right off, ite_eq_right off]
  go_step text run [ten, own]
  refine ⟨h.get user 112 8 (by decide), user.read words.version.1.2, ?_⟩
  have whole : (word version).toNat = version := by
    have := words.version.2.2
    rw [word, BitVec.toNat_ofNat]
    omega
  rw [read_half, words.version.2.1, whole]
  by_cases old : version < 2
  · rw [ite_eq_left (by simpa using old), ite_eq_left old]
    exact ⟨by dsimp only; decide, _, .refl, rfl,
      ⟨rfl, run.stack, run.thread, run.low, run.high⟩⟩
  rw [ite_eq_right (by simpa using old), ite_eq_right old]
  go_step text run [words.index.2]
  refine ⟨user.read words.count.1.2, user.read words.index.1.2, ?_⟩
  rw [ite_eq_right (by
    have under := words.count.2
    have same : (word i).toNat = i := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (under.trans (BitVec.isLt _))]
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or]
    refine ⟨by omega, fun eq => ?_⟩
    rw [eq] at under
    omega)]
  go_step text run [words.index.2, read_half]
  rw [Nip.octuple]
  refine ⟨user.read words.table.2, user.read words.entry.2, user.read words.sequence.1.2, ?_⟩
  have found : readLE s.mem (readLE s.mem (readLE s.mem (vm + 16) 8 + word (8 * i)) 8 + 88) 4 =
    word sequence := words.sequence.2.1
  rw [found, word_bit _ _ (by decide)]
  by_cases never : sequence.testBit 31 = true
  · rw [ite_eq_left never, ite_eq_left never]
    exact ⟨by dsimp only; decide, _, .refl, rfl,
      ⟨rfl, run.stack, run.thread, run.low, run.high⟩⟩
  rw [ite_eq_right never, ite_eq_right never]
  go_step text run [ten]
  have six := masked (k := sequence) (by have := words.sequence.2.2; omega)
  have five := masked (k := k) (by omega)
  have seven : (4194304 : Word).toInt = 0x400000 := by decide
  generalize sequence &&& 0x40ffff = a at six ⊢
  generalize k &&& 0x40ffff = b at five ⊢
  rw [six, seven]
  by_cases early : 0x400000 ≤ a
  · rw [ite_eq_left (by simpa using early)]
    go_step text run [five, seven]
    by_cases late : b < 0x400000
    · rw [ite_eq_left (by simpa using late)]
      refine ⟨by dsimp only; decide, _, .refl, rfl,
        ⟨?_, run.stack, run.thread, run.low, run.high⟩⟩
      rw [ite_eq_right (by omega)]
      rfl
    rw [ite_eq_right (by simpa using late)]
    go_step text 342 run [five, six]
    x86_sequence_order
  · rw [ite_eq_right (by simpa using early)]
    go_step text run [five, seven]
    by_cases late : b < 0x400000
    · rw [ite_eq_left (by simpa using late)]
      go_step text 342 run [five, six]
      x86_sequence_order
    rw [ite_eq_right (by simpa using late)]
    go_step text run [six, seven]
    rw [ite_eq_left (by simpa using early)]
    refine ⟨by dsimp only; decide, _, .refl, rfl,
      ⟨?_, run.stack, run.thread, run.low, run.high⟩⟩
    rw [ite_eq_right (by omega)]
    rfl

/-- The errors come back to these offsets and are returned. -/
theorem back (code : Linked p I start (here, btcdAMD64OpCheckSequenceVerify)) (user : Canonical p)
    {e : Nat} (exit : e ∈ [138, 395, 454, 520, 583, 656])
    (h : Kept p H layout sp g depth I start first l cost s.mem) (home : (72, 8, link) ∈ l)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + word e) sp g s) :
    Leaves p sp g link (· ≠ 0) s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at exit
  rcases exit with rfl | rfl | rfl | rfl | rfl | rfl <;> x86_time_back

/-- Each failed comparison makes an error. -/
theorem fails (code : Linked p I start (here, btcdAMD64OpCheckSequenceVerify)) (user : Canonical p)
    (h : Kept p H layout sp g depth I start first [(112, 8, vm), (72, 8, link)] cost s.mem)
    (deep : 8 ≤ depth) {o : Nat} (at_ : o ∈ [348, 407, 473, 536])
    (run : Runs (here + word o) sp g s) :
    Refuses p H I start here [395, 454, 520, 583, 656] sp g link depth cost first s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at at_
  rcases at_ with rfl | rfl | rfl | rfl
  · x86_time_block
    x86_time_error 57 87 395
  · x86_time_block
    x86_time_error 57 25 454
  · x86_time_block
    x86_time_error 57 59 520
  · x86_time_block
    x86_time_error 57 27 583

/-- The function returns nil from two places. -/
theorem nil (code : Linked p I start (here, btcdAMD64OpCheckSequenceVerify)) (user : Canonical p)
    {e : Nat} (exit : e ∈ [342, 599])
    (h : Kept p H layout sp g depth I start first l cost s.mem) (home : (72, 8, link) ∈ l)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + word e) sp g s) :
    Leaves p sp g link (· = 0) s := by
  have ret : readLE s.mem (sp + 72#64) 8 = link := h.holds (72, 8, link) home
  simp only [List.mem_cons, List.not_mem_nil, or_false] at exit
  rcases exit with rfl | rfl
  · x86_time_block
    go_step text run []
    x86_time_return
  · x86_time_block
    x86_time_return

/-- The code of OP_CHECKSEQUENCEVERIFY. -/
theorem code (code : Linked p I start (here, btcdAMD64OpCheckSequenceVerify)) (user : Canonical p) :
    TimeCode p H I start here 16 sequencePasses 694 [395, 454, 520, 583, 656] where
  opens := by x86_time_opens 4
  skip := by x86_time_skip
  keep := by x86_time_keep
  empty := by x86_time_empty
  peek := by x86_time_peek
  bad := by x86_time_bad
  negative := by x86_time_negative 17 656
  accept := by
    intro sp g link vm depth cost i lock version sequence first s n h canonical run fine value small
      high words pass
    simp only [sequencePasses, Bool.or_eq_true, decide_eq_true_eq] at pass
    refine arrives_bind (order code user h run fine value small high words) fun t ⟨mem, run⟩ => ?_
    rw [← mem] at h ⊢
    split at run
    · exact nil code user (by decide) h (by field_mem) canonical run
    · rename_i on
      obtain ⟨new, live, same, less⟩ := pass.resolve_left on
      rw [ite_eq_right (by omega), ite_eq_right (by rw [live]; decide), ite_eq_left same,
        ite_eq_left less] at run
      exact nil code user (by decide) h (by field_mem) canonical run
  refuse := by
    intro sp g link vm depth cost i lock version sequence first s n h deep run fine value small
      high words pass
    simp only [sequencePasses, Bool.or_eq_false_iff, decide_eq_false_iff_not] at pass
    refine arrives_bind (order code user h run fine value small high words) fun t ⟨mem, run⟩ => ?_
    rw [← mem] at h
    rw [ite_eq_right (by rw [pass.1]; decide)] at run
    split at run
    · exact fails code user h deep (by decide) run
    split at run
    · exact fails code user h deep (by decide) run
    rename_i new live
    split at run
    · rename_i same
      rw [ite_eq_right fun less => pass.2 ⟨by omega, by simpa using live, same, less⟩] at run
      exact fails code user h deep (by decide) run
    · exact fails code user h deep (by decide) run
  refused := fun exit h home canonical run => back code user exit h home canonical run
  canonical := by decide

end BtcLean.Impl.ISA.X86.Sequence
