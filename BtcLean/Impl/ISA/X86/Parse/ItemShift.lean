import BtcLean.Impl.ISA.RV64.Parse.ItemLayout
import BtcLean.Impl.ISA.X86.Parse.ParseHost
import BtcLean.Impl.ISA.X86.Parse.Parsed

/-!
  # The move of the items of a witness stack in Core on x86-64

  When the vector of items gets a larger block, a loop copies the headers.

  Checked claims:
  * `itemShift`: the loop copies all headers to the new block.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (part_slice slice_apart changes_parts changes_copy copy_append
  copy_keep copy_trans)
open BtcLean.Impl.ISA.RV64.Parse (copy_field shown_row owned_row row_last word_add)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v b c : Word}
  {n i cap : Nat} {start heap : Memory} {u u0 : Nat → Word} {g : Flags}

/-- The registers that the loop does not change. -/
abbrev itemHeld : List Nat := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- The records have arrived. -/
def ItemsShifted (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v b c : Word)
    (n cap : Nat) (start : Memory) (u0 : Nat → Word) (t : State) : Prop :=
  t.pc = coreAMD64ReadTxBase + 2197#64 ∧ t.fsBase = fs ∧ Changes [(c, 24 * cap)] start t.mem ∧
    Copy start t.mem c b (24 * n) ∧ Keeps itemHeld t.regs u0 ∧ Forward t.regs ∧
    ParseHost p lib H fs kind v t.mem

set_option maxRecDepth 65536 in
/-- One round moves the record at `x` to `y`. -/
theorem itemShiftStep {x y : Word} (env : ParseHost p lib H fs kind v heap)
    (src : Shown (reads p) 8 (x, 24)) (dst : Owned (reads p) (writes p) 8 (y, 24))
    (u0 : u 0 = x) (u2 : u 2 = y) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 2168#64, u, g, heap, fs⟩ fun t =>
      t.pc = (if u 6 = x + 24#64 then coreAMD64ReadTxBase + 2197#64
        else coreAMD64ReadTxBase + 2168#64) ∧ t.fsBase = fs ∧
      Changes [(y, 24)] heap t.mem ∧ Copy heap t.mem y x 24 ∧ t.regs 0 = x + 24#64 ∧
      t.regs 2 = y + 24#64 ∧ Keeps itemHeld t.regs u ∧ Forward t.regs ∧
      ParseHost p lib H fs kind v t.mem := by
  have code' := env.code .readTx
  x_run code' 2168 2197
  refine leads_pause (known := fun out => Changes [(y, 24)] heap out ∧
    readLE out y 8 = readLE heap x 8 ∧ readLE out (y + 8#64) 8 = readLE heap (x + 8#64) 8 ∧
    readLE out (y + 16#64) 8 = readLE heap (x + 16#64) 8 ∧ ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, by x_fact, env⟩ fun m1 ⟨changes, f0, f1, f2, env⟩ => ?_
  have joined : Copy heap m1 y x (8 + 8 + 8) :=
    copy_append (copy_append (copy_field (by decide) f0) (copy_field (by decide) f1))
      (copy_field (by decide) f2)
  exact .done ⟨rfl, rfl, changes, joined, by x_fact, by x_fact, by x_keeps, by x_fact, env⟩

/-- The loop that copies the records. `i` of them have arrived. -/
theorem itemShift (gap : Nat) : ∀ {i : Nat} {u : Nat → Word} {g : Flags} {heap : Memory},
    n = i + 1 + gap →
    ParseHost p lib H fs kind v heap → Shown (reads p) 8 (b, 24 * n) →
    Owned (reads p) (writes p) 8 (c, 24 * cap) → n ≤ cap → b.toNat + 24 * n < 2 ^ 64 →
    Apart (c, 24 * cap) (b, 24 * n) → Changes [(c, 24 * cap)] start heap →
    Copy start heap c b (24 * i) → u 0 = b + BitVec.ofNat 64 (24 * i) →
    u 2 = c + BitVec.ofNat 64 (24 * i) → u 6 = b + BitVec.ofNat 64 (24 * n) →
    Keeps itemHeld u u0 → Forward u →
    Leads p lib ⟨coreAMD64ReadTxBase + 2168#64, u, g, heap, fs⟩
      (ItemsShifted p lib H fs kind v b c n cap start u0) := by
  induction gap with
  | zero => ?_
  | succ gap next => ?_
  all_goals
    intro i u g heap dist env src dst fit low apart changes copied at0 at2 at6 kept df
    have lt : i < n := by omega
    have inside : Part (c + BitVec.ofNat 64 (24 * i), 24) (c, 24 * cap) := part_slice (by omega)
    have old : Part (b + BitVec.ofNat 64 (24 * i), 24) (b, 24 * n) := part_slice (by omega)
    have offDone : Apart (c + BitVec.ofNat 64 (24 * i), 24) (c, 24 * i) := by
      have := dst.2.1
      simpa using (slice_apart (a := c) (o := 0) (k := 24 * i) (q := 24 * i) (j := 24) (by omega)
        (by simp only at this; omega))
    refine (itemShiftStep env (shown_row (p := user p) (step := 24) src lt (by decide))
      (owned_row (p := user p) (step := 24) dst (Nat.lt_of_lt_of_le lt fit) (by decide)) at0 at2
      df).bind fun t ⟨pc, seg, moved, new, t0, t2, held, df', env'⟩ => ?_
    have changes' : Changes [(c, 24 * cap)] start t.mem :=
      changes.trans (changes_parts moved (by simpa using inside))
    have copied' : Copy start t.mem c b (24 * i + 24) :=
      copy_append (copy_keep copied moved (by simpa using offDone))
        (copy_trans new (changes_copy changes
          (by simpa using show Apart _ _ from fun x one two => apart x one (old x two))))
    rw [BitVec.add_assoc, word_add] at t0 t2
    rw [at6, BitVec.add_assoc, word_add] at pc
    obtain ⟨tpc, tr, tf, tm, tfs⟩ := t
    dsimp only at *
    subst pc seg
  · rw [ite_eq_left (by rw [show n = i + 1 by omega, Nat.mul_succ])]
    exact .done ⟨rfl, rfl, changes', by rwa [show n = i + 1 by omega, Nat.mul_succ],
      fun j mem => (held j mem).trans (kept j mem), df', env'⟩
  · rw [ite_eq_right (by rw [← Nat.mul_succ, row_last (by decide) lt low]; omega)]
    exact next (i := i + 1) (by omega) env' src dst fit low apart changes' (by rwa [Nat.mul_succ])
      (by rwa [Nat.mul_succ]) (by rwa [Nat.mul_succ]) (by
        rw [held 6 (by simp), at6]) (fun j mem => (held j mem).trans (kept j mem)) df'

end BtcLean.Impl.ISA.X86.Parse
