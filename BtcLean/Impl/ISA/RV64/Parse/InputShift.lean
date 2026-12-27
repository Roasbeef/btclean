import BtcLean.Impl.ISA.RV64.Parse.InputLayout
import BtcLean.Impl.ISA.RV64.Parse.MadeRows
import BtcLean.Impl.ISA.RV64.Parse.ParseHost
import BtcLean.Impl.ISA.RV64.Parse.ShortWords

/-!
  # The move of the inputs to a larger block in Core on RV64

  Checked claims:
  * `inputShift`: the loop moves all records without their padding and changes
    only the two blocks.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v b c : Word}
  {n cap : Nat} {start heap m out : Memory} {u u0 : Nat → Word}

/-- The registers that the loop does not change. -/
abbrev inputHeld : List Nat := [2, 3, 4, 8, 9, 16, 18, 19, 21, 23, 24, 25, 26]

/-- The bytes of an input that matter have arrived. -/
theorem input_moved {x y : Word} (one : Copy m out y x 36)
    (two : Copy m out (y + 40#64) (x + 40#64) 36) (three : Copy m out (y + 80#64) (x + 80#64) 24) :
    Moved inputLayout.live 104 m out y x := by
  rintro i lt (low | ⟨low, high⟩ | low)
  · exact one i low
  · have := two (i - 40) (by omega)
    rwa [BitVec.add_assoc, BitVec.add_assoc, word_add, Nat.add_sub_cancel' low] at this
  · have := three (i - 80) (by omega)
    rwa [BitVec.add_assoc, BitVec.add_assoc, word_add, Nat.add_sub_cancel' low] at this

set_option maxRecDepth 65536 in
/-- The end of a round. -/
private theorem inputShiftNext {x y : Word} (env : ParseHost p lib H cell kind v m)
    (u20 : u 20 = x) (u22 : u 22 = y) :
    Leads p lib ⟨coreRV64ReadInputsBase + 1292#64, u, m⟩ fun t =>
      t.pc = (if u 24 = x + 104#64 then coreRV64ReadInputsBase + 1452#64
        else coreRV64ReadInputsBase + 1304#64) ∧
      t.mem = m ∧ t.regs 20 = x + 104#64 ∧ t.regs 22 = y + 104#64 ∧ Keeps inputHeld t.regs u := by
  have code' := env.code .readInputs
  rv_run code' 1304 1452
  exact .done ⟨rfl, rfl, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩

set_option maxRecDepth 65536 in
/-- One round moves the record at `x` to `y`. -/
theorem inputShiftStep {x y : Word} (env : ParseHost p lib H cell kind v heap)
    (src : Owned p.readable p.writable 8 (x, 104)) (dst : Owned p.readable p.writable 8 (y, 104))
    (gap : Apart (y, 104) (x, 104)) (u20 : u 20 = x) (u22 : u 22 = y) (u25 : u 25 = 28#64) :
    Leads p lib ⟨coreRV64ReadInputsBase + 1304#64, u, heap⟩ fun t =>
      t.pc = (if u 24 = x + 104#64 then coreRV64ReadInputsBase + 1452#64
        else coreRV64ReadInputsBase + 1304#64) ∧
      Changes [(y, 104), (x + 68#64, 4)] heap t.mem ∧ Moved inputLayout.live 104 heap t.mem y x ∧
      t.regs 20 = x + 104#64 ∧ t.regs 22 = y + 104#64 ∧ Keeps inputHeld t.regs u ∧
      ParseHost p lib H cell kind v t.mem := by
  have code' := env.code .readInputs
  rv_run code'
  refine leads_pause (known := fun out => Changes [(y, 104), (x + 68#64, 4)] heap out ∧
    readLE out y 8 = readLE heap x 8 ∧
    readLE out (y + 8#64) 8 = readLE heap (x + 8#64) 8 ∧
    readLE out (y + 16#64) 8 = readLE heap (x + 16#64) 8 ∧
    readLE out (y + 24#64) 8 = readLE heap (x + 24#64) 8 ∧
    readLE out (y + 32#64) 4 = readLE heap (x + 32#64) 4 ∧
    readLE out (y + 40#64) 8 = readLE heap (x + 40#64) 8 ∧
    readLE out (y + 48#64) 8 = readLE heap (x + 48#64) 8 ∧
    readLE out (y + 56#64) 8 = readLE heap (x + 56#64) 8 ∧
    readLE out (y + 64#64) 4 = readLE heap (x + 64#64) 4 ∧
    readLE out (y + 68#64) 4 = readLE heap (x + 68#64) 4 ∧
    readLE out (y + 72#64) 4 = readLE heap (x + 72#64) 4 ∧
    readLE out (y + 80#64) 8 = readLE heap (x + 80#64) 8 ∧
    readLE out (y + 88#64) 8 = readLE heap (x + 88#64) 8 ∧
    readLE out (y + 96#64) 8 = readLE heap (x + 96#64) 8 ∧
    ParseHost p lib H cell kind v out)
    ⟨by region,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact; exact half_back, by rv_fact,
        by rv_fact, by rv_fact, by rv_fact; exact half_back, by rv_fact; exact half_back,
          by rv_fact; exact half_back, by rv_fact, by rv_fact, by rv_fact, env⟩
    fun out ⟨changes, f0, f1, f2, f3, f4, g0, g1, g2, g3, g4, g5, h0, h1, h2, env⟩ => ?_
  have left : Copy heap out y x (8 + 8 + 8 + 8 + 4) :=
    copy_append (copy_append (copy_append (copy_append (copy_field (by decide) f0)
      (copy_field (by decide) f1)) (copy_field (by decide) f2)) (copy_field (by decide) f3))
      (copy_field (by decide) f4)
  have middle : Copy heap out (y + 40#64) (x + 40#64) (8 + 8 + 8 + 4 + 4 + 4) := by
    refine copy_append (copy_append (copy_append (copy_append (copy_append
      (copy_field (by decide) g0) ?_) ?_) ?_) ?_) ?_ <;>
    · rw [BitVec.add_assoc, BitVec.add_assoc]
      exact copy_field (by decide) (by assumption)
  have right : Copy heap out (y + 80#64) (x + 80#64) (8 + 8 + 8) := by
    refine copy_append (copy_append (copy_field (by decide) h0) ?_) ?_ <;>
    · rw [BitVec.add_assoc, BitVec.add_assoc]
      exact copy_field (by decide) (by assumption)
  have moved := input_moved left middle right
  refine (inputShiftNext (x := x) (y := y) env (by rv_fact) (by rv_fact)).bind
    fun t ⟨at_, same, t20, t22, held⟩ => ?_
  refine .done ⟨?_, by rwa [same], by rwa [same], t20, t22, ?_, by rwa [same]⟩
  · rw [at_]
    simp only [↓readPut]
  · have rest :
      Keeps inputHeld (put (put (put (put (put u 15 0#64) 14 (readLE heap (x + 96#64) 8)) 13
        (readLE heap (x + 88#64) 8)) 12 (readLE heap (x + 80#64) 8)) 11
        (readLE heap (x + 40#64) 8)) u := by
      clear u25
      rv_keeps
    exact fun j mem => (held j mem).trans (rest j mem)

/-- The records have arrived. -/
def InputsShifted (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v b c : Word)
    (n cap : Nat) (start : Memory) (u0 : Nat → Word) (t : State) : Prop :=
  t.pc = coreRV64ReadInputsBase + 1452#64 ∧
    Changes [(c, 104 * cap), (b, 104 * n)] start t.mem ∧
    (∀ i < n, Moved inputLayout.live 104 start t.mem (c + BitVec.ofNat 64 (104 * i))
      (b + BitVec.ofNat 64 (104 * i))) ∧
    Keeps inputHeld t.regs u0 ∧ ParseHost p lib H cell kind v t.mem

/-- The loop that moves the records. `i` of them have arrived. -/
theorem inputShift (gap : Nat) : ∀ {i : Nat} {u : Nat → Word} {heap : Memory}, n = i + 1 + gap →
    ParseHost p lib H cell kind v heap → Owned p.readable p.writable 8 (b, 104 * n) →
    Owned p.readable p.writable 8 (c, 104 * cap) → n ≤ cap → b.toNat + 104 * n < 2 ^ 64 →
    Apart (c, 104 * cap) (b, 104 * n) → Changes [(c, 104 * cap), (b, 104 * i)] start heap →
    (∀ j < i, Moved inputLayout.live 104 start heap (c + BitVec.ofNat 64 (104 * j))
      (b + BitVec.ofNat 64 (104 * j))) → u 20 = b + BitVec.ofNat 64 (104 * i) →
    u 22 = c + BitVec.ofNat 64 (104 * i) → u 24 = b + BitVec.ofNat 64 (104 * n) →
    u 25 = 28#64 → Keeps inputHeld u u0 →
    Leads p lib ⟨coreRV64ReadInputsBase + 1304#64, u, heap⟩
      (InputsShifted p lib H cell kind v b c n cap start u0) := by
  induction gap with
  | zero => ?_
  | succ gap next => ?_
  all_goals
    intro i u heap dist env src dst fit low apart changes done u20 u22 u24 u25 kept
    have lt : i < n := by omega
    have top := dst.2.1
    simp only at top
    have inside : Part (c + BitVec.ofNat 64 (104 * i), 104) (c, 104 * cap) := part_slice (by omega)
    have old : Part (b + BitVec.ofNat 64 (104 * i), 104) (b, 104 * n) := part_slice (by omega)
    have clear : Part (b, 104 * i) (b, 104 * n) := by
      simpa using part_slice (a := b) (o := 0) (k := 104 * i) (n := 104 * n) (by omega)
    have front : Part (b, 104 * i) (b, 104 * (i + 1)) := by
      simpa using part_slice (a := b) (o := 0) (k := 104 * i) (n := 104 * (i + 1)) (by omega)
    have field : Part (b + BitVec.ofNat 64 (104 * i) + 68#64, 4) (b, 104 * (i + 1)) := by
      rw [BitVec.add_assoc, word_add]
      exact part_slice (by omega)
    have field' : Part (b + BitVec.ofNat 64 (104 * i) + 68#64, 4)
        (b + BitVec.ofNat 64 (104 * i), 104) := part_slice (o := 68) (by decide)
    have offOld : Apart (b, 104 * i) (b + BitVec.ofNat 64 (104 * i), 104) := by
      simpa using (slice_apart (a := b) (o := 0) (k := 104 * i) (q := 104 * i) (j := 104) (by omega)
        (by omega)).symm
    have here : Copy start heap (b + BitVec.ofNat 64 (104 * i)) (b + BitVec.ofNat 64 (104 * i))
        104 := changes_copy changes (by simpa using ⟨apart.mono_right old, offOld⟩)
    refine (inputShiftStep env (owned_row (step := 104) src lt (by decide))
      (owned_row (step := 104) dst (Nat.lt_of_lt_of_le lt fit) (by decide))
      ((apart.mono inside).mono_right old) u20 u22 u25).bind
      fun t ⟨pc, moved, new, t20, t22, held, env'⟩ => ?_
    have changes' : Changes [(c, 104 * cap), (b, 104 * (i + 1))] start t.mem :=
      (changes_parts changes (by simpa using ⟨.inl .refl, .inr front⟩)).trans
        (changes_parts moved (by simpa using ⟨.inl inside, .inr field⟩))
    have done' (j : Nat) (less : j < i + 1) : Moved inputLayout.live 104 start t.mem
        (c + BitVec.ofNat 64 (104 * j)) (b + BitVec.ofNat 64 (104 * j)) := by
      by_cases last : j = i
      · subst last
        exact new.trans (.copy here)
      · have row : Part (c + BitVec.ofNat 64 (104 * j), 104) (c, 104 * cap) :=
          part_slice (by omega)
        have off : Apart (c + BitVec.ofNat 64 (104 * i), 104)
            (c + BitVec.ofNat 64 (104 * j), 104) := slice_apart (by omega) (by omega)
        exact (Moved.copy (changes_copy moved (by
          simpa using ⟨off, ((apart.mono row).mono_right (field'.trans old)).symm⟩))).trans
          (done j (by omega))
    rw [BitVec.add_assoc, word_add] at t20 t22
    rw [u24, BitVec.add_assoc, word_add] at pc
    obtain ⟨tpc, tr, tm⟩ := t
    dsimp only at *
    subst pc
  · rw [ite_eq_left (by rw [show n = i + 1 by omega, Nat.mul_succ])]
    obtain rfl : n = i + 1 := by omega
    exact .done ⟨rfl, changes', done', fun j mem => (held j mem).trans (kept j mem), env'⟩
  · rw [ite_eq_right (by rw [← Nat.mul_succ, row_last (by decide) lt low]; omega)]
    exact next (i := i + 1) (by omega) env' src dst fit low apart changes' done' t20 t22
      ((held 24 (by simp)).trans u24) ((held 25 (by simp)).trans u25)
      fun j mem => (held j mem).trans (kept j mem)

end BtcLean.Impl.ISA.RV64.Parse
