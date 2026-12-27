import BtcLean.Impl.ISA.RV64.Parse.InputShift
import BtcLean.Impl.ISA.RV64.Parse.ShortWords
import BtcLean.Impl.ISA.X86.Parse.ParseHost

/-!
  # The move of the inputs in Core on x86-64

  When the vector grows, the code moves each record into the new block. It
  takes the script of an input away from the old record and keeps everything
  that the input owns.

  Checked claims:
  * `inputShiftStep`: a round of the loop moves one record.
  * `inputShift`: the loop moves all records.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (changes_copy changes_parts copy_append part_slice slice_apart)
open BtcLean.Impl.ISA.RV64.Parse (Moved copy_field inputLayout input_moved owned_row row_last
  word_add)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v b c : Word}
  {n i cap : Nat} {start heap m out : Memory} {u u0 : Nat → Word} {g : Flags}

/-- The registers that the loop does not change. -/
abbrev inputHeld : List Nat := [3, 4, 5, 8, 10, 11, 12, 13, 14, 15, 16, 17]

/-- The records have arrived. -/
def InputsShifted (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v b c : Word)
    (n cap : Nat) (start : Memory) (u0 : Nat → Word) (t : State) : Prop :=
  t.pc = coreAMD64ReadInputsBase + 1179#64 ∧ t.fsBase = fs ∧
    Changes [(c, 104 * cap), (b, 104 * n)] start t.mem ∧
    (∀ i < n, Moved inputLayout.live 104 start t.mem (c + BitVec.ofNat 64 (104 * i))
      (b + BitVec.ofNat 64 (104 * i))) ∧
    Keeps inputHeld t.regs u0 ∧ Forward t.regs ∧ ParseHost p lib H fs kind v t.mem

set_option maxRecDepth 65536 in
/-- One round moves the record at `x` to `y`. -/
theorem inputShiftStep {x y : Word} (env : ParseHost p lib H fs kind v heap)
    (src : Owned (reads p) (writes p) 8 (x, 104)) (dst : Owned (reads p) (writes p) 8 (y, 104))
    (gap : Apart (y, 104) (x, 104)) (u0 : u 0 = x) (u1 : u 1 = y) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadInputsBase + 1041#64, u, g, heap, fs⟩ fun t =>
      t.pc = (if u 8 = x + 104#64 then coreAMD64ReadInputsBase + 1179#64
        else coreAMD64ReadInputsBase + 1041#64) ∧ t.fsBase = fs ∧
      Changes [(y, 104), (x + 68#64, 4)] heap t.mem ∧ Moved inputLayout.live 104 heap t.mem y x ∧
      t.regs 0 = x + 104#64 ∧ t.regs 1 = y + 104#64 ∧ t.regs 8 = u 8 ∧
      Keeps inputHeld t.regs u ∧ Forward t.regs ∧ ParseHost p lib H fs kind v t.mem := by
  have code' := env.code .readInputs
  x_run code' 1041 1179
  refine leads_pause (known := fun out => Changes [(y, 104), (x + 68#64, 4)] heap out ∧
    readLE out y 8 = readLE heap x 8 ∧
    readLE out (y + 8#64) 8 = readLE heap (x + 8#64) 8 ∧
    readLE out (y + 16#64) 8 = readLE heap (x + 16#64) 8 ∧
    readLE out (y + 24#64) 8 = readLE heap (x + 24#64) 8 ∧
    readLE out (y + 32#64) 4 = readLE heap (x + 32#64) 4 ∧
    readLE out (y + 40#64) 8 = readLE heap (x + 40#64) 8 ∧
    readLE out (y + 48#64) 4 = readLE heap (x + 48#64) 4 ∧
    readLE out (y + 52#64) 8 = readLE heap (x + 52#64) 8 ∧
    readLE out (y + 60#64) 8 = readLE heap (x + 60#64) 8 ∧
    readLE out (y + 68#64) 4 = readLE heap (x + 68#64) 4 ∧
    readLE out (y + 72#64) 4 = readLE heap (x + 72#64) 4 ∧
    readLE out (y + 80#64) 8 = readLE heap (x + 80#64) 8 ∧
    readLE out (y + 88#64) 8 = readLE heap (x + 88#64) 8 ∧
    readLE out (y + 96#64) 8 = readLE heap (x + 96#64) 8 ∧
    ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact, by
        x_fact
        exact (load_part_32 (s := 0) (by decide) rfl (by decide)).trans (by rw [BitVec.add_zero]),
          by x_fact, by
        x_fact
        exact (load_part_32 (s := 0) (by decide) rfl (by decide)).trans (by rw [BitVec.add_zero]),
          by x_fact, by x_fact, by
        x_fact
        exact (load_part_32 (s := 0) (by decide) rfl (by decide)).trans (by rw [BitVec.add_zero]),
          by
        x_fact
        exact (load_part_32 (s := 0) (by decide) rfl (by decide)).trans (by rw [BitVec.add_zero]),
          by x_fact, by x_fact, by x_fact, env⟩
    fun m1 ⟨changes, f0, f1, f2, f3, f4, g0, g1, k0, k1, g3, g4, h0, h1, h2, env⟩ => ?_
  have left : Copy heap m1 y x (8 + 8 + 8 + 8 + 4) :=
    copy_append (copy_append (copy_append (copy_append (copy_field (by decide) f0)
      (copy_field (by decide) f1)) (copy_field (by decide) f2)) (copy_field (by decide) f3))
      (copy_field (by decide) f4)
  have middle : Copy heap m1 (y + 40#64) (x + 40#64) (8 + 4 + 8 + 8 + 4 + 4) := by
    refine copy_append (copy_append (copy_append (copy_append (copy_append
      (copy_field (by decide) g0) ?_) ?_) ?_) ?_) ?_
    all_goals rw [BitVec.add_assoc, BitVec.add_assoc]
    · exact copy_field (by decide) g1
    · exact copy_field (by decide) k0
    · exact copy_field (by decide) k1
    · exact copy_field (by decide) g3
    · exact copy_field (by decide) g4
  have right : Copy heap m1 (y + 80#64) (x + 80#64) (8 + 8 + 8) := by
    refine copy_append (copy_append (copy_field (by decide) h0) ?_) ?_ <;>
    · rw [BitVec.add_assoc, BitVec.add_assoc]
      exact copy_field (by decide) (by assumption)
  have moved := input_moved left middle right
  have code' := env.code .readInputs
  x_run code' 1041 1179
  exact .done ⟨rfl, rfl, changes, moved, by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact,
    env⟩

/-- The loop that moves the records. `i` of them have arrived. -/
theorem inputShift (gap : Nat) : ∀ {i : Nat} {u : Nat → Word} {g : Flags} {heap : Memory},
    n = i + 1 + gap →
    ParseHost p lib H fs kind v heap → Owned (reads p) (writes p) 8 (b, 104 * n) →
    Owned (reads p) (writes p) 8 (c, 104 * cap) → n ≤ cap → b.toNat + 104 * n < 2 ^ 64 →
    Apart (c, 104 * cap) (b, 104 * n) → Changes [(c, 104 * cap), (b, 104 * i)] start heap →
    (∀ j < i, Moved inputLayout.live 104 start heap (c + BitVec.ofNat 64 (104 * j))
      (b + BitVec.ofNat 64 (104 * j))) → u 0 = b + BitVec.ofNat 64 (104 * i) →
    u 1 = c + BitVec.ofNat 64 (104 * i) → u 8 = b + BitVec.ofNat 64 (104 * n) →
    Keeps inputHeld u u0 → Forward u →
    Leads p lib ⟨coreAMD64ReadInputsBase + 1041#64, u, g, heap, fs⟩
      (InputsShifted p lib H fs kind v b c n cap start u0) := by
  induction gap with
  | zero => ?_
  | succ gap next => ?_
  all_goals
    intro i u g heap dist env src dst fit low apart changes done at0 at1 at8 kept df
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
    refine (inputShiftStep env (owned_row (p := user p) (step := 104) src lt (by decide))
      (owned_row (p := user p) (step := 104) dst (Nat.lt_of_lt_of_le lt fit) (by decide))
      ((apart.mono inside).mono_right old) at0 at1 df).bind
      fun t ⟨pc, seg, moved, new, t0, t1, t8, held, df', env'⟩ => ?_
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
    rw [BitVec.add_assoc, word_add] at t0 t1
    rw [at8, BitVec.add_assoc, word_add] at pc
    obtain ⟨tpc, tr, tf, tm, tfs⟩ := t
    dsimp only at *
    subst pc seg
  · rw [ite_eq_left (by rw [show n = i + 1 by omega, Nat.mul_succ])]
    obtain rfl : n = i + 1 := by omega
    exact .done ⟨rfl, rfl, changes', done', fun j mem => (held j mem).trans (kept j mem), df', env'⟩
  · rw [ite_eq_right (by rw [← Nat.mul_succ, row_last (by decide) lt low]; omega)]
    exact next (i := i + 1) (by omega) env' src dst fit low apart changes' done'
      (by rwa [Nat.mul_succ]) (by rwa [Nat.mul_succ]) (t8.trans at8)
      (fun j mem => (held j mem).trans (kept j mem)) df'

end BtcLean.Impl.ISA.X86.Parse
