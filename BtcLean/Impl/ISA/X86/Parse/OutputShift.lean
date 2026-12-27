import BtcLean.Impl.ISA.RV64.Parse.OutputShift
import BtcLean.Impl.ISA.X86.Parse.ParseHost

/-!
  # Moving the outputs to a larger block in Core on x86-64

  Checked claims:
  * `outputShift`: the loop copies all records.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (changes_copy changes_parts copy_append copy_keep copy_trans
  part_slice slice_apart)
open BtcLean.Impl.ISA.RV64.Parse (copy_field owned_row row_last shown_row word_add)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v b c : Word}
  {n i cap : Nat} {start heap : Memory} {u u0 : Nat → Word} {g : Flags}

/-- The registers that the loop does not change. -/
abbrev outputHeld : List Nat := [3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15]

/-- The records have arrived. -/
def OutputsShifted (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v b c : Word)
    (n cap : Nat) (start : Memory) (u0 : Nat → Word) (t : State) : Prop :=
  t.pc = coreAMD64ReadOutputsBase + 644#64 ∧ t.fsBase = fs ∧ Changes [(c, 40 * cap)] start t.mem ∧
    Copy start t.mem c b (40 * n) ∧ Keeps outputHeld t.regs u0 ∧ Forward t.regs ∧
    ParseHost p lib H fs kind v t.mem

set_option maxRecDepth 65536 in
/-- One round moves the record at `x` to `y`. -/
theorem outputShiftStep {x y : Word} (env : ParseHost p lib H fs kind v heap)
    (src : Shown (reads p) 8 (x, 40)) (dst : Owned (reads p) (writes p) 8 (y, 40))
    (gap : Apart (y, 40) (x, 40)) (u0 : u 0 = x) (u1 : u 1 = y) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadOutputsBase + 600#64, u, g, heap, fs⟩ fun t =>
      t.pc = (if u 10 = x + 40#64 then coreAMD64ReadOutputsBase + 644#64
        else coreAMD64ReadOutputsBase + 600#64) ∧ t.fsBase = fs ∧
      Changes [(y, 40)] heap t.mem ∧ Copy heap t.mem y x 40 ∧ t.regs 0 = x + 40#64 ∧
      t.regs 1 = y + 40#64 ∧ t.regs 10 = u 10 ∧ Keeps outputHeld t.regs u ∧ Forward t.regs ∧
      ParseHost p lib H fs kind v t.mem := by
  have code' := env.code .readOutputs
  x_run code' 600 644
  refine leads_pause (known := fun out => Changes [(y, 40)] heap out ∧
    readLE out y 8 = readLE heap x 8 ∧ readLE out (y + 8#64) 8 = readLE heap (x + 8#64) 8 ∧
    readLE out (y + 16#64) 4 = readLE heap (x + 16#64) 4 ∧
    readLE out (y + 20#64) 8 = readLE heap (x + 20#64) 8 ∧
    readLE out (y + 28#64) 8 = readLE heap (x + 28#64) 8 ∧
    readLE out (y + 36#64) 4 = readLE heap (x + 36#64) 4 ∧ ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, by
      x_fact
      exact (load_part_32 (s := 0) (by decide) rfl (by decide)).trans (by rw [BitVec.add_zero]),
      by x_fact, by x_fact, by
      x_fact
      exact (load_part_32 (s := 0) (by decide) rfl (by decide)).trans (by rw [BitVec.add_zero]),
      env⟩
    fun m1 ⟨changes, f0, f1, f2, f3, f4, f5, env⟩ => ?_
  have joined : Copy heap m1 y x (8 + 8 + 4 + 8 + 8 + 4) :=
    copy_append (copy_append (copy_append (copy_append (copy_append (copy_field (by decide) f0)
      (copy_field (by decide) f1)) (copy_field (by decide) f2)) (copy_field (by decide) f3))
      (copy_field (by decide) f4)) (copy_field (by decide) f5)
  exact .done ⟨rfl, rfl, changes, joined, by x_fact, by x_fact, by x_fact, by x_keeps, by x_fact,
    env⟩

/-- The loop that copies the records. `i` of them have arrived. -/
theorem outputShift (gap : Nat) : ∀ {i : Nat} {u : Nat → Word} {g : Flags} {heap : Memory},
    n = i + 1 + gap →
    ParseHost p lib H fs kind v heap → Shown (reads p) 8 (b, 40 * n) →
    Owned (reads p) (writes p) 8 (c, 40 * cap) → n ≤ cap → b.toNat + 40 * n < 2 ^ 64 →
    Apart (c, 40 * cap) (b, 40 * n) → Changes [(c, 40 * cap)] start heap →
    Copy start heap c b (40 * i) → u 0 = b + BitVec.ofNat 64 (40 * i) →
    u 1 = c + BitVec.ofNat 64 (40 * i) → u 10 = b + BitVec.ofNat 64 (40 * n) →
    Keeps outputHeld u u0 → Forward u →
    Leads p lib ⟨coreAMD64ReadOutputsBase + 600#64, u, g, heap, fs⟩
      (OutputsShifted p lib H fs kind v b c n cap start u0) := by
  induction gap with
  | zero => ?_
  | succ gap next => ?_
  all_goals
    intro i u g heap dist env src dst fit low apart changes copied at0 at1 at10 kept df
    have lt : i < n := by omega
    have inside : Part (c + BitVec.ofNat 64 (40 * i), 40) (c, 40 * cap) := part_slice (by omega)
    have old : Part (b + BitVec.ofNat 64 (40 * i), 40) (b, 40 * n) := part_slice (by omega)
    have offDone : Apart (c + BitVec.ofNat 64 (40 * i), 40) (c, 40 * i) := by
      have := dst.2.1
      simpa using (slice_apart (a := c) (o := 0) (k := 40 * i) (q := 40 * i) (j := 40) (by omega)
        (by simp only at this; omega))
    refine (outputShiftStep env (shown_row (p := user p) (step := 40) src lt (by decide))
      (owned_row (p := user p) (step := 40) dst (Nat.lt_of_lt_of_le lt fit) (by decide))
      (fun x one two => apart x (inside x one) (old x two)) at0 at1 df).bind
      fun t ⟨pc, seg, moved, new, t0, t1, t10, held, df', env'⟩ => ?_
    have changes' : Changes [(c, 40 * cap)] start t.mem :=
      changes.trans (changes_parts moved (by simpa using inside))
    have copied' : Copy start t.mem c b (40 * i + 40) :=
      copy_append (copy_keep copied moved (by simpa using offDone))
      (copy_trans new
      (changes_copy changes
      (by simpa using show Apart _ _ from fun x one two => apart x one (old x two))))
    rw [BitVec.add_assoc, word_add] at t0 t1
    rw [at10, BitVec.add_assoc, word_add] at pc
    obtain ⟨tpc, tr, tf, tm, tfs⟩ := t
    dsimp only at *
    subst pc seg
  · rw [ite_eq_left (by rw [show n = i + 1 by omega, Nat.mul_succ])]
    exact .done
      ⟨rfl, rfl, changes',
        by rwa [show n = i + 1 by omega, Nat.mul_succ], fun j mem =>
          (held j mem).trans (kept j mem), df', env'⟩
  · rw [ite_eq_right (by rw [← Nat.mul_succ, row_last (by decide) lt low]; omega)]
    exact next (i := i + 1) (by omega) env' src dst fit low apart changes' (by rwa [Nat.mul_succ])
      (by rwa [Nat.mul_succ]) (by rwa [Nat.mul_succ])
      (t10.trans at10) (fun j mem => (held j mem).trans (kept j mem)) df'

end BtcLean.Impl.ISA.X86.Parse
