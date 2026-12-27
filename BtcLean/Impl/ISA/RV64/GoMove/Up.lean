import BtcLean.Impl.ISA.RV64.GoMove.Stage

/-!
  # memmove from the low end on RV64

  The function copies pieces of 64, 32, 16 and 8 bytes in words if both
  pointers have the same distance from a multiple of eight. Otherwise it
  copies pieces of 8 bytes one byte at a time. The rest follows in pieces of 4
  and 1 bytes. The names of the theorems give the size of the next piece.

  Checked claims:
  * from each loop, the function copies the remaining bytes and returns
-/

namespace BtcLean.Impl.ISA.RV64.GoMove

open BtcLean.Impl.Btcd.RiscV (Word Memory State put readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {n k : Nat}

set_option maxRecDepth 65536

/-- Pieces of one byte. -/
theorem one_byte_up (call : Call p r n true) : ∀ k u heap, Stage p m r n true k u heap →
    Leads p lib ⟨532064#64, u, heap⟩ (Moved r m n) := by
  intro k
  induction k with
  | zero =>
    intro u heap stage
    have code := stage.code
    simp only [GoMoveRV64.image] at code
    rv_run code
    rw [ite_eq_left ((stage.zero call).mpr rfl)]
    exact stage.finish call
  | succ k ih =>
    intro u heap stage
    obtain ⟨src, dst⟩ := stage.reach_up call (c := 1) (by omega)
    have code := stage.code
    simp only [GoMoveRV64.image] at code
    rv_run code
    rw [ite_eq_right (mt (stage.zero call).mp (by omega))]
    rv_run code 392
    refine ih _ _ (stage.next_up call (c := 1) (by omega) ?_ ?_ ?_ ?_ ?_
      (copy_bytes fun i lt => ?_))
    all_goals try rv_fact
    interval_cases i
    simp only [BitVec.add_zero]

/-- Pieces of 4 bytes. -/
private theorem four_bytes_loop_up (call : Call p r n true) :
    ∀ k u heap, Stage p m r n true k u heap → u 9 = 4#64 →
      4 ≤ k → Leads p lib ⟨532022#64, u, heap⟩ (Moved r m n) := by
  refine Stage.loop (exit := 532064#64) (by decide)
    (fun k u heap stage u9 le next => ?_)
    fun k u heap stage _ _ => one_byte_up call k u heap stage
  obtain ⟨src, dst⟩ := stage.reach_up call le
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  refine next _ _ _ (stage.again call le rfl (by decide))
    (stage.next_up call le ?_ ?_ ?_ ?_ ?_ (copy_bytes fun i lt => ?_))
    ?_
  all_goals try rv_fact
  interval_cases i <;> simp only [readMemory, BitVec.add_zero]

/-- Pieces of 4 bytes, if at least 4 remain. -/
theorem four_bytes_up (call : Call p r n true)
    (stage : Stage p m r n true k u heap) :
    Leads p lib ⟨532016#64, u, heap⟩ (Moved r m n) := by
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  rw [stage.count call]
  refine leads_branch (fun few => ?_) fun more => ?_
  · exact one_byte_up call k _ _ (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
  · exact four_bytes_loop_up call k _ _
      (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
      (by rv_fact) (by omega)

/-- Pieces of 8 bytes. -/
private theorem eight_bytes_loop_up (call : Call p r n true) :
    ∀ k u heap, Stage p m r n true k u heap → u 9 = 8#64 →
      8 ≤ k → Leads p lib ⟨531942#64, u, heap⟩ (Moved r m n) := by
  refine Stage.loop (exit := 532016#64) (by decide)
    (fun k u heap stage u9 le next => ?_)
    fun k u heap stage _ _ => four_bytes_up call stage
  obtain ⟨src, dst⟩ := stage.reach_up call le
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  refine next _ _ _ (stage.again call le rfl (by decide))
    (stage.next_up call le ?_ ?_ ?_ ?_ ?_ (copy_bytes fun i lt => ?_))
    ?_
  all_goals try rv_fact
  interval_cases i <;> simp only [readMemory, BitVec.add_zero]

/-- Pieces of 8 bytes, if at least 8 remain. -/
theorem eight_bytes_up (call : Call p r n true)
    (stage : Stage p m r n true k u heap) :
    Leads p lib ⟨531936#64, u, heap⟩ (Moved r m n) := by
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  rw [stage.count call]
  refine leads_branch (fun few => ?_) fun more => ?_
  · exact four_bytes_up call (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
  · exact eight_bytes_loop_up call k _ _
      (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
      (by rv_fact) (by omega)

/-- The end of the loop. -/
private theorem one_word_end_up (call : Call p r n true)
    (stage : Stage p m r n true k u heap) (_ : Even u) :
    Leads p lib ⟨531928#64, u, heap⟩ (Moved r m n) := by
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  refine leads_branch (fun none => ?_) fun _ => ?_
  · obtain rfl := (stage.zero call).mp none
    exact stage.finish call
  · rv_run code 344
    exact four_bytes_up call stage

/-- Pieces of one word. -/
private theorem one_word_loop_up (call : Call p r n true) :
    ∀ k u heap, Stage p m r n true k u heap → Even u ∧ u 9 = 8#64 →
      8 ≤ k → Leads p lib ⟨531914#64, u, heap⟩ (Moved r m n) := by
  refine Stage.loop (exit := 531928#64) (by decide)
    (fun k u heap stage fact le next => ?_)
    fun k u heap stage fact _ => one_word_end_up call stage fact.1
  obtain ⟨even, u9⟩ := fact
  obtain ⟨src, dst⟩ := stage.reach_up call le
  replace src := shown_even src even.src
  replace dst := owned_even dst even.dst
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  refine next _ _ _ (stage.again call le rfl (by decide))
    (stage.next_up call le ?_ ?_ ?_ ?_ ?_ (copy_words (w := 1) fun i lt => ?_))
    ⟨even.move (e := 8#64) (by rv_fact) (by rv_fact) (by decide), ?_⟩
  all_goals try rv_fact
  interval_cases i
  simp only [Nat.reduceMul, BitVec.add_zero, BitVec.ushiftRight_zero, BitVec.setWidth_eq]

/-- Pieces of one word, if at least one remains. -/
theorem one_word_up (call : Call p r n true)
    (stage : Stage p m r n true k u heap) (even : Even u) :
    Leads p lib ⟨531908#64, u, heap⟩ (Moved r m n) := by
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  rw [stage.count call]
  refine leads_branch (fun few => ?_) fun more => ?_
  · exact four_bytes_up call (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
  · exact one_word_loop_up call k _ _
      (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
      ⟨even.same (by rv_fact) (by rv_fact), by rv_fact⟩ (by omega)

/-- The end of the loop. -/
private theorem two_words_end_up (call : Call p r n true)
    (stage : Stage p m r n true k u heap) (even : Even u) :
    Leads p lib ⟨531904#64, u, heap⟩ (Moved r m n) := by
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  refine leads_branch (fun none => ?_) fun _ => ?_
  · obtain rfl := (stage.zero call).mp none
    exact stage.finish call
  · exact one_word_up call stage even

/-- Pieces of two words. -/
private theorem two_words_loop_up (call : Call p r n true) :
    ∀ k u heap, Stage p m r n true k u heap → Even u ∧ u 9 = 16#64 →
      16 ≤ k → Leads p lib ⟨531886#64, u, heap⟩ (Moved r m n) := by
  refine Stage.loop (exit := 531904#64) (by decide)
    (fun k u heap stage fact le next => ?_)
    fun k u heap stage fact _ => two_words_end_up call stage fact.1
  obtain ⟨even, u9⟩ := fact
  obtain ⟨src, dst⟩ := stage.reach_up call le
  replace src := shown_even src even.src
  replace dst := owned_even dst even.dst
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  refine next _ _ _ (stage.again call le rfl (by decide))
    (stage.next_up call le ?_ ?_ ?_ ?_ ?_ (copy_words (w := 2) fun i lt => ?_))
    ⟨even.move (e := 16#64) (by rv_fact) (by rv_fact) (by decide), ?_⟩
  all_goals try rv_fact
  interval_cases i <;> simp only [Nat.reduceMul, readMemory, BitVec.add_zero]

/-- Pieces of two words, if at least two remain. -/
theorem two_words_up (call : Call p r n true)
    (stage : Stage p m r n true k u heap) (even : Even u) :
    Leads p lib ⟨531880#64, u, heap⟩ (Moved r m n) := by
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  rw [stage.count call]
  refine leads_branch (fun few => ?_) fun more => ?_
  · exact one_word_up call (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
      (even.same (by rv_fact) (by rv_fact))
  · exact two_words_loop_up call k _ _
      (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
      ⟨even.same (by rv_fact) (by rv_fact), by rv_fact⟩ (by omega)

/-- The end of the loop. -/
private theorem four_words_end_up (call : Call p r n true)
    (stage : Stage p m r n true k u heap) (even : Even u) :
    Leads p lib ⟨531876#64, u, heap⟩ (Moved r m n) := by
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  refine leads_branch (fun none => ?_) fun _ => ?_
  · obtain rfl := (stage.zero call).mp none
    exact stage.finish call
  · exact two_words_up call stage even

/-- Pieces of four words. -/
private theorem four_words_loop_up (call : Call p r n true) :
    ∀ k u heap, Stage p m r n true k u heap → Even u ∧ u 9 = 32#64 →
      32 ≤ k → Leads p lib ⟨531838#64, u, heap⟩ (Moved r m n) := by
  refine Stage.loop (exit := 531876#64) (by decide)
    (fun k u heap stage fact le next => ?_)
    fun k u heap stage fact _ => four_words_end_up call stage fact.1
  obtain ⟨even, u9⟩ := fact
  obtain ⟨src, dst⟩ := stage.reach_up call le
  replace src := shown_even src even.src
  replace dst := owned_even dst even.dst
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  refine next _ _ _ (stage.again call le rfl (by decide))
    (stage.next_up call le ?_ ?_ ?_ ?_ ?_ (copy_words (w := 4) fun i lt => ?_))
    ⟨even.move (e := 32#64) (by rv_fact) (by rv_fact) (by decide), ?_⟩
  all_goals try rv_fact
  interval_cases i <;> simp only [Nat.reduceMul, readMemory, BitVec.add_zero]

/-- Pieces of four words, if at least four remain. -/
theorem four_words_up (call : Call p r n true)
    (stage : Stage p m r n true k u heap) (even : Even u) :
    Leads p lib ⟨531830#64, u, heap⟩ (Moved r m n) := by
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  rw [stage.count call]
  refine leads_branch (fun few => ?_) fun more => ?_
  · exact two_words_up call (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
      (even.same (by rv_fact) (by rv_fact))
  · exact four_words_loop_up call k _ _
      (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
      ⟨even.same (by rv_fact) (by rv_fact), by rv_fact⟩ (by omega)

/-- The end of the loop. -/
private theorem eight_words_end_up (call : Call p r n true)
    (stage : Stage p m r n true k u heap) (even : Even u) :
    Leads p lib ⟨531826#64, u, heap⟩ (Moved r m n) := by
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  refine leads_branch (fun none => ?_) fun _ => ?_
  · obtain rfl := (stage.zero call).mp none
    exact stage.finish call
  · exact four_words_up call stage even

/-- Pieces of eight words. -/
private theorem eight_words_loop_up (call : Call p r n true) :
    ∀ k u heap, Stage p m r n true k u heap → Even u ∧ u 9 = 64#64 →
      64 ≤ k → Leads p lib ⟨531754#64, u, heap⟩ (Moved r m n) := by
  refine Stage.loop (exit := 531826#64) (by decide)
    (fun k u heap stage fact le next => ?_)
    fun k u heap stage fact _ => eight_words_end_up call stage fact.1
  obtain ⟨even, u9⟩ := fact
  obtain ⟨src, dst⟩ := stage.reach_up call le
  replace src := shown_even src even.src
  replace dst := owned_even dst even.dst
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  refine next _ _ _ (stage.again call le rfl (by decide))
    (stage.next_up call le ?_ ?_ ?_ ?_ ?_ (copy_words (w := 8) fun i lt => ?_))
    ⟨even.move (e := 64#64) (by rv_fact) (by rv_fact) (by decide), ?_⟩
  all_goals try rv_fact
  interval_cases i <;> simp only [Nat.reduceMul, readMemory, BitVec.add_zero]

/-- Pieces of words, if both pointers are multiples of eight. -/
theorem words_up (call : Call p r n true)
    (stage : Stage p m r n true k u heap) (even : Even u) :
    Leads p lib ⟨531732#64, u, heap⟩ (Moved r m n) := by
  have code := stage.code
  simp only [GoMoveRV64.image] at code
  rv_run code
  rw [stage.count call]
  refine leads_branch (fun few => ?_) fun _ => ?_
  · exact one_word_up call (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
      (even.same (by rv_fact) (by rv_fact))
  rv_run code
  rw [stage.count call]
  refine leads_branch (fun few => ?_) fun _ => ?_
  · exact two_words_up call (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
      (even.same (by rv_fact) (by rv_fact))
  rv_run code
  rw [stage.count call]
  refine leads_branch (fun few => ?_) fun more => ?_
  · exact four_words_up call (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
      (even.same (by rv_fact) (by rv_fact))
  · exact eight_words_loop_up call k _ _
      (stage.regs (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact))
      ⟨even.same (by rv_fact) (by rv_fact), by rv_fact⟩ (by omega)

end BtcLean.Impl.ISA.RV64.GoMove
