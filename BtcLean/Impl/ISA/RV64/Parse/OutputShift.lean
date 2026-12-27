import BtcLean.Impl.ISA.RV64.Parse.MadeRows
import BtcLean.Impl.ISA.RV64.Parse.ParseHost
import BtcLean.Impl.ISA.RV64.Parse.ShortWords

/-!
  # The move of the outputs to a larger block in Core on RV64

  Checked claims:
  * `outputShift`: the loop copies all records and changes only the new block.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v b c : Word}
  {n i cap : Nat} {start heap : Memory} {u u0 : Nat → Word}

/-- The registers that the loop does not change. -/
abbrev outputHeld : List Nat := [2, 3, 4, 8, 9, 11, 18, 19, 20, 21, 22, 23, 25, 26]

/-- The records have arrived. -/
def OutputsShifted (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v b c : Word)
    (n cap : Nat) (start : Memory) (u0 : Nat → Word) (t : State) : Prop :=
  t.pc = coreRV64ReadOutputsBase + 856#64 ∧ Changes [(c, 40 * cap)] start t.mem ∧
    Copy start t.mem c b (40 * n) ∧ Keeps outputHeld t.regs u0 ∧ ParseHost p lib H cell kind v t.mem

set_option maxRecDepth 65536 in
/-- One round moves the record at `x` to `y`. -/
theorem outputShiftStep {x y : Word} (env : ParseHost p lib H cell kind v heap)
    (src : Shown p.readable 8 (x, 40)) (dst : Owned p.readable p.writable 8 (y, 40))
    (gap : Apart (y, 40) (x, 40)) (u15 : u 15 = x) (u16 : u 16 = y) :
    Leads p lib ⟨coreRV64ReadOutputsBase + 796#64, u, heap⟩ fun t =>
      t.pc = (if u 31 = x + 40#64 then coreRV64ReadOutputsBase + 856#64
        else coreRV64ReadOutputsBase + 796#64) ∧
      Changes [(y, 40)] heap t.mem ∧ Copy heap t.mem y x 40 ∧ t.regs 15 = x + 40#64 ∧
      t.regs 16 = y + 40#64 ∧ t.regs 31 = u 31 ∧ Keeps outputHeld t.regs u ∧
      ParseHost p lib H cell kind v t.mem := by
  have code' := env.code .readOutputs
  rv_run code' 796 856
  refine leads_pause (known := fun out => Changes [(y, 40)] heap out ∧
    readLE out y 8 = readLE heap x 8 ∧ readLE out (y + 8#64) 8 = readLE heap (x + 8#64) 8 ∧
    readLE out (y + 16#64) 8 = readLE heap (x + 16#64) 8 ∧
    readLE out (y + 24#64) 8 = readLE heap (x + 24#64) 8 ∧
    readLE out (y + 32#64) 4 = readLE heap (x + 32#64) 4 ∧
    readLE out (y + 36#64) 4 = readLE heap (x + 36#64) 4 ∧ ParseHost p lib H cell kind v out)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact; exact half_back,
      by rv_fact; exact half_back, env⟩
    fun m1 ⟨changes, f0, f1, f2, f3, f4, f5, env⟩ => ?_
  have joined : Copy heap m1 y x (8 + 8 + 8 + 8 + 4 + 4) :=
    copy_append (copy_append (copy_append (copy_append (copy_append (copy_field (by decide) f0)
      (copy_field (by decide) f1)) (copy_field (by decide) f2)) (copy_field (by decide) f3))
      (copy_field (by decide) f4)) (copy_field (by decide) f5)
  exact .done ⟨rfl, changes, joined, by rv_fact, by rv_fact, by rv_fact, by rv_keeps, env⟩

/-- The loop that copies the records. `i` of them have arrived. -/
theorem outputShift (gap : Nat) : ∀ {i : Nat} {u : Nat → Word} {heap : Memory}, n = i + 1 + gap →
    ParseHost p lib H cell kind v heap → Shown p.readable 8 (b, 40 * n) →
    Owned p.readable p.writable 8 (c, 40 * cap) → n ≤ cap → b.toNat + 40 * n < 2 ^ 64 →
    Apart (c, 40 * cap) (b, 40 * n) → Changes [(c, 40 * cap)] start heap →
    Copy start heap c b (40 * i) → u 15 = b + BitVec.ofNat 64 (40 * i) →
    u 16 = c + BitVec.ofNat 64 (40 * i) → u 31 = b + BitVec.ofNat 64 (40 * n) →
    Keeps outputHeld u u0 →
    Leads p lib ⟨coreRV64ReadOutputsBase + 796#64, u, heap⟩
      (OutputsShifted p lib H cell kind v b c n cap start u0) := by
  induction gap with
  | zero => ?_
  | succ gap next => ?_
  all_goals
    intro i u heap dist env src dst fit low apart changes copied u15 u16 u31 kept
    have lt : i < n := by omega
    have inside : Part (c + BitVec.ofNat 64 (40 * i), 40) (c, 40 * cap) := part_slice (by omega)
    have old : Part (b + BitVec.ofNat 64 (40 * i), 40) (b, 40 * n) := part_slice (by omega)
    have offDone : Apart (c + BitVec.ofNat 64 (40 * i), 40) (c, 40 * i) := by
      have := dst.2.1
      simpa using (slice_apart (a := c) (o := 0) (k := 40 * i) (q := 40 * i) (j := 40) (by omega)
        (by simp only at this; omega))
    refine (outputShiftStep env (shown_row (step := 40) src lt (by decide))
      (owned_row (step := 40) dst (Nat.lt_of_lt_of_le lt fit) (by decide))
      (fun x one two => apart x (inside x one) (old x two)) u15 u16).bind
      fun t ⟨pc, moved, new, t15, t16, t31, held, env'⟩ => ?_
    have changes' : Changes [(c, 40 * cap)] start t.mem :=
      changes.trans (changes_parts moved (by simpa using inside))
    have copied' : Copy start t.mem c b (40 * i + 40) :=
      copy_append (copy_keep copied moved (by simpa using offDone))
      (copy_trans new
      (changes_copy changes
      (by simpa using show Apart _ _ from fun x one two => apart x one (old x two))))
    rw [BitVec.add_assoc, word_add] at t15 t16
    rw [u31, BitVec.add_assoc, word_add] at pc
    obtain ⟨tpc, tr, tm⟩ := t
    dsimp only at *
    subst pc
  · rw [ite_eq_left (by rw [show n = i + 1 by omega, Nat.mul_succ])]
    exact .done
      ⟨rfl, changes',
        by rwa [show n = i + 1 by omega, Nat.mul_succ], fun j mem =>
          (held j mem).trans (kept j mem), env'⟩
  · rw [ite_eq_right (by rw [← Nat.mul_succ, row_last (by decide) lt low]; omega)]
    exact next (i := i + 1) (by omega) env' src dst fit low apart changes' (by rwa [Nat.mul_succ])
      (by rwa [Nat.mul_succ]) (by rwa [Nat.mul_succ])
      (t31.trans u31) (fun j mem => (held j mem).trans (kept j mem))

end BtcLean.Impl.ISA.RV64.Parse
