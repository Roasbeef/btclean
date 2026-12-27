import BtcLean.Impl.ISA.RV64.Parse.MadeRows
import BtcLean.Impl.ISA.RV64.Parse.ParseHost
import BtcLean.Impl.ISA.RV64.Parse.ShortWords

/-!
  # The move of the shared pointers to a larger block in Core on RV64

  Checked claims:
  * `refShift`: the loop copies all records and changes only the new block.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v b c : Word}
  {n i cap : Nat} {start heap : Memory} {u u0 : Nat → Word}

/-- The registers that the loop does not change. -/
abbrev refHeld : List Nat := [2, 3, 4, 9, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26]

/-- The records have arrived. -/
def RefsShifted (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v b c : Word)
    (n cap : Nat) (start : Memory) (u0 : Nat → Word) (t : State) : Prop :=
  t.pc = coreRV64ReadTxsBase + 430#64 ∧ Changes [(c, 16 * cap)] start t.mem ∧
    Copy start t.mem c b (16 * n) ∧ Keeps refHeld t.regs u0 ∧ ParseHost p lib H cell kind v t.mem

set_option maxRecDepth 65536 in
/-- One round moves the record at `x` to `y`. -/
theorem refShiftStep {x y : Word} (env : ParseHost p lib H cell kind v heap)
    (src : Shown p.readable 8 (x, 16)) (dst : Owned p.readable p.writable 8 (y, 16))
    (u15 : u 15 = x) (u14 : u 14 = y) :
    Leads p lib ⟨coreRV64ReadTxsBase + 414#64, u, heap⟩ fun t =>
      t.pc = (if u 16 = x + 16#64 then coreRV64ReadTxsBase + 430#64
        else coreRV64ReadTxsBase + 414#64) ∧
      Changes [(y, 16)] heap t.mem ∧ Copy heap t.mem y x 16 ∧ t.regs 15 = x + 16#64 ∧
      t.regs 14 = y + 16#64 ∧ t.regs 16 = u 16 ∧ Keeps refHeld t.regs u ∧
      ParseHost p lib H cell kind v t.mem := by
  have code' := env.code .readTxs
  rv_run code' 414 430
  refine leads_pause (known := fun out => Changes [(y, 16)] heap out ∧
    readLE out y 8 = readLE heap x 8 ∧ readLE out (y + 8#64) 8 = readLE heap (x + 8#64) 8 ∧
    ParseHost p lib H cell kind v out) ⟨by region, by rv_fact, by rv_fact, env⟩
    fun m1 ⟨changes, f0, f1, env⟩ => ?_
  have joined : Copy heap m1 y x (8 + 8) :=
    copy_append (copy_field (by decide) f0) (copy_field (by decide) f1)
  exact .done ⟨rfl, changes, joined, by rv_fact, by rv_fact, by rv_fact, by rv_keeps, env⟩

/-- The loop that copies the records. `i` of them have arrived. -/
theorem refShift (gap : Nat) : ∀ {i : Nat} {u : Nat → Word} {heap : Memory}, n = i + 1 + gap →
    ParseHost p lib H cell kind v heap → Shown p.readable 8 (b, 16 * n) →
    Owned p.readable p.writable 8 (c, 16 * cap) → n ≤ cap → b.toNat + 16 * n < 2 ^ 64 →
    Apart (c, 16 * cap) (b, 16 * n) → Changes [(c, 16 * cap)] start heap →
    Copy start heap c b (16 * i) → u 15 = b + BitVec.ofNat 64 (16 * i) →
    u 14 = c + BitVec.ofNat 64 (16 * i) → u 16 = b + BitVec.ofNat 64 (16 * n) →
    Keeps refHeld u u0 →
    Leads p lib ⟨coreRV64ReadTxsBase + 414#64, u, heap⟩
      (RefsShifted p lib H cell kind v b c n cap start u0) := by
  induction gap with
  | zero => ?_
  | succ gap next => ?_
  all_goals
    intro i u heap dist env src dst fit low apart changes copied u15 u14 u16 kept
    have lt : i < n := by omega
    have inside : Part (c + BitVec.ofNat 64 (16 * i), 16) (c, 16 * cap) := part_slice (by omega)
    have old : Part (b + BitVec.ofNat 64 (16 * i), 16) (b, 16 * n) := part_slice (by omega)
    have offDone : Apart (c + BitVec.ofNat 64 (16 * i), 16) (c, 16 * i) := by
      have := dst.2.1
      simpa using (slice_apart (a := c) (o := 0) (k := 16 * i) (q := 16 * i) (j := 16) (by omega)
        (by simp only at this; omega))
    refine (refShiftStep env (shown_row (step := 16) src lt (by decide))
      (owned_row (step := 16) dst (Nat.lt_of_lt_of_le lt fit) (by decide)) u15 u14).bind
      fun t ⟨pc, moved, new, t15, t14, t16, held, env'⟩ => ?_
    have changes' : Changes [(c, 16 * cap)] start t.mem :=
      changes.trans (changes_parts moved (by simpa using inside))
    have copied' : Copy start t.mem c b (16 * i + 16) :=
      copy_append (copy_keep copied moved (by simpa using offDone))
        (copy_trans new (changes_copy changes (by
          simpa using show Apart _ _ from fun x one two => apart x one (old x two))))
    rw [BitVec.add_assoc, word_add] at t15 t14
    rw [u16, BitVec.add_assoc, word_add] at pc
    obtain ⟨tpc, tr, tm⟩ := t
    dsimp only at *
    subst pc
  · rw [ite_eq_left (by rw [show n = i + 1 by omega, Nat.mul_succ])]
    exact .done ⟨rfl, changes', by rwa [show n = i + 1 by omega, Nat.mul_succ],
      fun j mem => (held j mem).trans (kept j mem), env'⟩
  · rw [ite_eq_right (by rw [← Nat.mul_succ, row_last (by decide) lt low]; omega)]
    exact next (i := i + 1) (by omega) env' src dst fit low apart changes'
      (by rwa [Nat.mul_succ]) (by rwa [Nat.mul_succ]) (by rwa [Nat.mul_succ])
      (t16.trans u16) (fun j mem => (held j mem).trans (kept j mem))

end BtcLean.Impl.ISA.RV64.Parse
