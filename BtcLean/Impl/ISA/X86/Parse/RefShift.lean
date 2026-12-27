import BtcLean.Impl.ISA.X86.Parse.OutputShift

/-!
  # The move of the shared pointers to a new block on x86-64

  Checked claims:
  * `refShift`: the loop copies the pointers of the old block to the new block.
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
abbrev refHeld : List Nat := [1, 3, 4, 5, 7, 8, 9, 12, 13, 14, 15]

/-- The pointers have arrived. -/
def RefsShifted (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v b c : Word)
    (n cap : Nat) (start : Memory) (u0 : Nat → Word) (t : State) : Prop :=
  t.pc = coreAMD64ReadTxsBase + 695#64 ∧ t.fsBase = fs ∧ Changes [(c, 16 * cap)] start t.mem ∧
    Copy start t.mem c b (16 * n) ∧ Keeps refHeld t.regs u0 ∧ Forward t.regs ∧
    ParseHost p lib H fs kind v t.mem

set_option maxRecDepth 65536 in
/-- One round moves the pointer at `b + o` to `c + o`. -/
theorem refShiftStep {o : Word} (env : ParseHost p lib H fs kind v heap)
    (src : Shown (reads p) 8 (b + o, 16)) (dst : Owned (reads p) (writes p) 8 (c + o, 16))
    (u0 : u 0 = o) (u1 : u 1 = c) (u9 : u 9 = b) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxsBase + 672#64, u, g, heap, fs⟩ fun t =>
      t.pc = (if (u 6 + 1#64).toNat < (u 7).toNat then coreAMD64ReadTxsBase + 672#64
        else coreAMD64ReadTxsBase + 695#64) ∧ t.fsBase = fs ∧
      Changes [(c + o, 16)] heap t.mem ∧ Copy heap t.mem (c + o) (b + o) 16 ∧
      t.regs 0 = o + 16#64 ∧ t.regs 6 = u 6 + 1#64 ∧ Keeps refHeld t.regs u ∧ Forward t.regs ∧
      ParseHost p lib H fs kind v t.mem := by
  have code' := env.code .readTxs
  x_run code' 672 695
  refine leads_pause (known := fun out => Changes [(c + o, 16)] heap out ∧
    readLE out (c + o) 8 = readLE heap (b + o) 8 ∧
    readLE out (c + (o + 8#64)) 8 = readLE heap (b + (o + 8#64)) 8 ∧
    ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact; simp, by x_fact; simp, env⟩ fun m1 ⟨changes, f0, f1, env⟩ => ?_
  rw [← BitVec.add_assoc, ← BitVec.add_assoc] at f1
  have joined : Copy heap m1 (c + o) (b + o) (8 + 8) :=
    copy_append (copy_field (by decide) f0) (copy_field (by decide) f1)
  exact .done ⟨rfl, rfl, changes, joined, by x_fact, by x_fact,
    by clear u0 u1 u9; x_keeps, by x_fact, env⟩

/-- The loop that copies the pointers. `i` of them have arrived. -/
theorem refShift (gap : Nat) : ∀ {i : Nat} {u : Nat → Word} {g : Flags} {heap : Memory},
    n = i + 1 + gap →
    ParseHost p lib H fs kind v heap → Shown (reads p) 8 (b, 16 * n) →
    Owned (reads p) (writes p) 8 (c, 16 * cap) → n ≤ cap → b.toNat + 16 * n < 2 ^ 64 →
    Apart (c, 16 * cap) (b, 16 * n) → Changes [(c, 16 * cap)] start heap →
    Copy start heap c b (16 * i) → u 0 = BitVec.ofNat 64 (16 * i) → u 1 = c → u 9 = b →
    u 6 = BitVec.ofNat 64 i → u 7 = BitVec.ofNat 64 n → Keeps refHeld u u0 → Forward u →
    Leads p lib ⟨coreAMD64ReadTxsBase + 672#64, u, g, heap, fs⟩
      (RefsShifted p lib H fs kind v b c n cap start u0) := by
  induction gap with
  | zero => ?_
  | succ gap next => ?_
  all_goals
    intro i u g heap dist env src dst fit low apart changes copied at0 at1 at9 at6 at7 kept df
    have lt : i < n := by omega
    have inside : Part (c + BitVec.ofNat 64 (16 * i), 16) (c, 16 * cap) := part_slice (by omega)
    have old : Part (b + BitVec.ofNat 64 (16 * i), 16) (b, 16 * n) := part_slice (by omega)
    have offDone : Apart (c + BitVec.ofNat 64 (16 * i), 16) (c, 16 * i) := by
      have := dst.2.1
      simpa using (slice_apart (a := c) (o := 0) (k := 16 * i) (q := 16 * i) (j := 16) (by omega)
        (by simp only at this; omega))
    refine (refShiftStep env (shown_row (p := user p) (step := 16) src lt (by decide))
      (owned_row (p := user p) (step := 16) dst (Nat.lt_of_lt_of_le lt fit) (by decide))
      at0 at1 at9 df).bind fun t ⟨pc, seg, moved, new, t0, t6, held, df', env'⟩ => ?_
    have changes' : Changes [(c, 16 * cap)] start t.mem :=
      changes.trans (changes_parts moved (by simpa using inside))
    have copied' : Copy start t.mem c b (16 * i + 16) :=
      copy_append (copy_keep copied moved (by simpa using offDone))
      (copy_trans new
      (changes_copy changes
      (by simpa using show Apart _ _ from fun x one two => apart x one (old x two))))
    rw [word_add] at t0
    rw [at6, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, word_add] at t6 pc
    rw [at7, toNat_small (by omega), toNat_small (by omega)] at pc
    have t1 : t.regs 1 = c := (held 1 (by decide)).trans at1
    have t9 : t.regs 9 = b := (held 9 (by decide)).trans at9
    have t7 : t.regs 7 = BitVec.ofNat 64 n := (held 7 (by decide)).trans at7
    obtain ⟨tpc, tr, tf, tm, tfs⟩ := t
    dsimp only at *
    subst pc seg
  · rw [ite_eq_right (by omega)]
    exact .done
      ⟨rfl, rfl, changes', by rwa [show n = i + 1 by omega, Nat.mul_succ], fun j mem =>
        (held j mem).trans (kept j mem), df', env'⟩
  · rw [ite_eq_left (by omega)]
    exact next (i := i + 1) (by omega) env' src dst fit low apart changes' (by rwa [Nat.mul_succ])
      (by rwa [Nat.mul_succ]) t1 t9 t6 t7 (fun j mem => (held j mem).trans (kept j mem)) df'

end BtcLean.Impl.ISA.X86.Parse
