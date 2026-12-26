import BtcLean.Impl.ISA.RV64.ExecuteFinish
import BtcLean.Impl.ISA.RV64.ExecuteSwitchHeader
import BtcLean.Impl.ISA.RV64.ExecuteSwitchInstall
import BtcLean.Impl.ISA.RV64.LoopStep

/-!
  # The code of btcd's Step between two scripts on RV64

  At the end of a script Step clears the altstack and two numbers. Then the
  index of the script, the P2SH mark and the witness program select one of four
  cases. In the default case Step goes to the next script and skips an empty
  one. If no script is left, then the engine is done.

  Checked claims:
  * Each block does what this module says, for every index and every number of
    scripts.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Execute (resetCounters)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

namespace Stepping

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f vm table text : Word}
  {n k len cap : Nat}

/-- No conditional is open, so Step clears the altstack. -/
theorem closes (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (self : r 5 = vm) (read : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (closed : readLE m (vm + 360) 8 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 272, r, m⟩ fun t =>
      t.pc = btcdRV64DropNBase ∧ t.regs 1 = btcdRV64EngineStepBase + word 292 ∧
        t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 320 ∧
        t.regs 11 = readLE m (vm + 328) 8 ∧ t.mem = m := by
  step_piece 272 20
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  rw [self]
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  rw [closed, ite_eq_right (by decide)]
  rv_block mapped
  simp only [self]
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A conditional is open at the end of the script. -/
theorem unclosed (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (self : r 5 = vm) (read : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (opened : readLE m (vm + 360) 8 ≠ 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 272, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + word 1182 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.mem = m := by
  step_piece 272 8
  rw [self]
  refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by rwa [bne_iff_ne])]
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

/-- The default case: the first script of a spend that is not P2SH, the second
script if there is no witness program either, the third one if there is nothing
to do after it, and all later ones. -/
def Default (index : Nat) (mark program : Word) : Prop :=
  (index = 0 ∧ mark = 0) ∨ (index = 1 ∧ mark = 0 ∧ program = 0) ∨
    (index = 2 ∧ (program = 0 ∨ mark = 0)) ∨ 3 ≤ index

/-- The comparison of the index with a small number. -/
theorem index_ne (small : n < 2 ^ 63) (i : Nat) (few : i < 2 ^ 63) :
    ((word n + -word i : Word) != 0) = decide (n ≠ i) := by
  have value (a : Nat) (lt : a < 2 ^ 63) : (word a).toNat = a := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
  refine not_congr ⟨fun zero => ?_, fun eq => ?_⟩
  · have same : word n = word i := by
      rw [← BitVec.sub_eq_add_neg] at zero
      bv_omega
    rw [← value n small, same, value i few]
  · rw [eq, ← BitVec.sub_eq_add_neg, BitVec.sub_self]
    rfl

/-- A byte of the engine can be read. -/
theorem byte_slot (read : Span p.readable vm 440) (o : Word) (fits : o.toNat + 1 ≤ 440) :
    DataAccess p.readable (vm + o) 1 :=
  ⟨Nat.mod_one _, by simpa using read.field o.toNat 1 fits⟩

/-- After the first script Step looks at the index again. -/
theorem later (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (self : r 10 = vm) (read : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (index : readLE m (vm + 152) 8 = word n) (small : n < 2 ^ 63) (some : n ≠ 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 302, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + word (if n = 1 then 386 else 686) ∧ t.regs 2 = r 2 ∧
        t.regs 27 = r 27 ∧ t.regs 5 = word n ∧ t.regs 10 = vm ∧ (n = 1 → t.regs 6 = 0) ∧
        t.mem = m := by
  step_piece 302 84
  rw [self, index]
  refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
  have ne := index_ne small 0 (by decide)
  have one : ((word n + -1 : Word) != 0) = decide (n ≠ 1) := index_ne small 1 (by decide)
  rw [show word n + -word 0 = word n by rw [word, word]; simp] at ne
  rw [ite_eq_left (by rw [ne]; simpa using some)]
  rv_block mapped 84
  rw [one]
  subst eq
  by_cases eq : n = 1
  · rw [ite_eq_right (by simpa using eq), ite_eq_left eq]
    refine ⟨_, .refl, rfl, rfl, rfl, rfl, self, fun _ => ?_, rfl⟩
    subst eq
    exact (by decide : (word 1 + -1 : Word) = 0)
  · rw [ite_eq_left (by simpa using eq), ite_eq_right eq]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, self, fun one => absurd one eq, rfl⟩

/-- The code that every case after the second script enters. -/
theorem third (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (self : r 10 = vm) (index : r 5 = word n) (read : Span p.readable vm 440)
    (lined : vm.toNat % 8 = 0) (small : n < 2 ^ 63)
    (kind : n = 2 → readLE m (vm + 392) 8 = 0 ∨ readLE m (vm + 82) 1 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 686, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + word 806 ∧ t.regs 2 = r 2 ∧
        t.regs 27 = r 27 ∧ t.regs 5 = word n ∧ t.regs 10 = vm ∧ t.mem = m := by
  step_piece 686 24
  have two : ((word n + -2 : Word) != 0) = decide (n ≠ 2) := index_ne small 2 (by decide)
  rw [index, two]
  by_cases ne : n = 2
  swap
  · rw [ite_eq_left (by simpa using ne)]
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, index, self, rfl⟩
  rw [ite_eq_right (by simpa using ne)]
  rv_block mapped 24
  simp only [self]
  refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
  by_cases none : readLE m (vm + 392) 8 = 0
  · rw [none, ite_eq_left (by decide)]
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, index, self, rfl⟩
  have mark := (kind ne).resolve_left none
  rw [ite_eq_right (by simpa using none)]
  rv_block mapped 24
  simp only [self]
  refine ⟨byte_slot read 82 (by decide), ?_⟩
  rw [mark, ite_eq_left (by decide)]
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, index, self, rfl⟩

/-- Step selects the default case. -/
theorem default_case (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (self : r 10 = vm) (read : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (index : readLE m (vm + 152) 8 = word n) (small : n < 2 ^ 63)
    (kind : Default n (readLE m (vm + 82) 1) (readLE m (vm + 392) 8)) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 302, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + word 806 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 5 = word n ∧ t.regs 10 = vm ∧ t.mem = m := by
  by_cases zero : n = 0
  · subst zero
    have mark : readLE m (vm + 82) 1 = 0 := by
      unfold Default at kind
      rcases kind with ⟨-, both⟩ | ⟨bad, -⟩ | ⟨bad, -⟩ | bad
      · exact both
      all_goals exact absurd bad (by decide)
    exact Execute.plainUnlocking image run read lined self index mark
  refine arrives (later image run self read lined index small zero)
    fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, idx1, self1, one1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 idx1 self1 one1 mem1
  subst mem1
  have finish {r2 : Nat → Word} (sp2 : r2 2 = r1 2) (g2 : r2 27 = r1 27) (idx2 : r2 5 = word n)
      (self2 : r2 10 = vm) (none : n = 2 → readLE m1 (vm + 392) 8 = 0 ∨
        readLE m1 (vm + 82) 1 = 0) :
      CheckedArrives p ⟨btcdRV64EngineStepBase + word 686, r2, m1⟩ fun t =>
        t.pc = btcdRV64EngineStepBase + word 806 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
          t.regs 5 = word n ∧ t.regs 10 = vm ∧ t.mem = m1 := by
    obtain ⟨t, path, pc3, sp3, g3, rest⟩ := third image run self2 idx2 read lined small none
    exact ⟨t, path, pc3, sp3.trans (sp2.trans sp1), g3.trans (g2.trans g1), rest⟩
  by_cases one : n = 1
  · rw [ite_eq_left one] at pc1
    subst pc1
    have ⟨mark, program⟩ : readLE m1 (vm + 82) 1 = 0 ∧ readLE m1 (vm + 392) 8 = 0 := by
      unfold Default at kind
      rcases kind with ⟨eq, -⟩ | ⟨-, both⟩ | ⟨eq, -⟩ | le
      · exact absurd eq zero
      · exact both
      · omega
      · omega
    step_piece 386 24
    simp only [self1, mark]
    refine ⟨byte_slot read 82 (by decide), ?_⟩
    rw [ite_eq_right (by decide)]
    rv_block mapped 24
    simp only [one1 one]
    rw [ite_eq_right (by decide)]
    rv_block mapped 24
    simp only [self1, program]
    refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide), ?_⟩
    rw [ite_eq_right (by decide)]
    rv_block mapped 24
    subst eq
    exact finish rfl rfl idx1 self1 fun two => by omega
  · rw [ite_eq_right one] at pc1
    subst pc1
    refine finish rfl rfl idx1 self1 fun two => ?_
    unfold Default at kind
    rcases kind with ⟨eq, -⟩ | ⟨eq, -⟩ | ⟨-, either⟩ | le
    · exact absurd eq zero
    · exact absurd eq one
    · exact either
    · omega

/-- Step counts the script. -/
theorem advances (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (self : r 10 = vm) (index : r 5 = word n) (write : Span p.writable vm 440)
    (lined : vm.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 806, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + word 814 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 5 = vm ∧ t.mem = storeLE 8 m (vm + 152) (word (n + 1)) := by
  step_piece 806 8
  simp only [self, index, store64]
  rw [show (word n + 1 : Word) = word (n + 1) from (BitVec.ofNat_add n 1).symm]
  refine putCode mapped ex (Spend.rvSlot write lined (by decide) (by decide) (by decide))
    fun mapped => ?_
  rv_block mapped 8
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, self, rfl⟩

/-- The address of a row in the list of scripts. -/
theorem row_place (table : Word) (n : Nat) :
    table + word n * 24 = table + word (24 * n) := by
  rw [word, word, Nat.mul_comm, BitVec.ofNat_mul]
  rfl

/-- The address of a field in this row. -/
theorem row_field (table o : Word) (n : Nat) :
    table + (word n * 24 + o) = table + word (24 * n) + o := by
  rw [← BitVec.add_assoc, row_place]

/-- A field of such a row can be read. -/
theorem row_slot (row : Span p.readable (table + word (24 * n)) 24)
    (lined : table.toNat % 8 = 0) (o : Word) (fits : o.toNat + 8 ≤ 24) (even : o.toNat % 8 = 0) :
    DataAccess p.readable (table + word (24 * n) + o) 8 := by
  refine Spend.rvSlot row ?_ fits (by decide) even
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- No script is left, so there is no empty one to skip. -/
theorem skips_none (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (self : r 5 = vm) (read : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (index : readLE m (vm + 152) 8 = word n) (count : readLE m (vm + 136) 8 = word k)
    (small : n < 2 ^ 63) (last : k ≤ n) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 814, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + word 862 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 5 = vm ∧ t.regs 8 = 24 ∧ t.mem = m := by
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  step_piece 814 48
  simp only [self]
  refine ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
  rw [index, count, ite_eq_left (by
    rw [decide_eq_true_eq, Checks.signed (by omega), Checks.signed small]
    omega)]
  rv_block mapped 48
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, self, rfl, rfl⟩

/-- Step looks at the length of the next script and skips an empty one. -/
theorem skips (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (self : r 5 = vm) (read : Span p.readable vm 440) (write : Span p.writable vm 440)
    (lined : vm.toNat % 8 = 0)
    (index : readLE m (vm + 152) 8 = word n) (count : readLE m (vm + 136) 8 = word k)
    (small : k < 2 ^ 63) (more : n < k) (list : readLE m (vm + 128) 8 = table)
    (row : Span p.readable (table + word (24 * n)) 24) (even : table.toNat % 8 = 0)
    (size : readLE m (table + word (24 * n) + 8) 8 = word len) (fits : len < 2 ^ 63) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 814, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + word 862 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 5 = vm ∧ t.regs 8 = 24 ∧
        t.mem = if len = 0 then storeLE 8 m (vm + 152) (word (n + 1)) else m := by
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  step_piece 814 48
  simp only [self]
  refine ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
  rw [index, count, ite_eq_right (by
    rw [decide_eq_true_eq, Checks.signed small, Checks.signed (by omega)]
    omega)]
  rv_block mapped 48
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)]
  rv_block mapped 48
  simp only [self, list, row_place, row_field]
  refine ⟨slot _ (by decide) (by decide), row_slot row even 8 (by decide) (by decide), ?_⟩
  rw [size]
  by_cases none : len = 0
  · subst none
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    rv_block mapped 48
    simp only [self, store64]
    rw [show (word n + 1 : Word) = word (n + 1) from (BitVec.ofNat_add n 1).symm]
    refine putCode mapped ex (Spend.rvSlot write lined (by decide) (by decide) (by decide))
      fun mapped => ?_
    rv_block mapped 48
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, self, rfl, rfl⟩
  · have some : (word len != 0) = true := by
      rw [bne_iff_ne]
      intro zero
      have := congrArg BitVec.toNat zero
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact none this
    rw [ite_eq_left some, ite_eq_right none]
    subst eq
    exact ⟨_, .refl, rfl, rfl, rfl, self, rfl, rfl⟩

/-- No script is left. -/
theorem finishes (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (self : r 5 = vm) (read : Span p.readable vm 440) (write : Span p.writable vm 440)
    (lined : vm.toNat % 8 = 0)
    (index : readLE m (vm + 152) 8 = word n) (count : readLE m (vm + 136) 8 = word k)
    (small : n < 2 ^ 63) (last : k ≤ n) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 862, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + word 1168 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.mem = storeLE 8 m (vm + 168) 0 := by
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  step_piece 862 16
  simp only [self, store64]
  refine putCode mapped ex (Spend.rvSlot write lined (by decide) (by decide) (by decide))
    fun mapped => ?_
  rv_block mapped 16
  simp (disch := decide) only [self, DisjointRead.read_field, index, count]
  refine ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by
    rw [decide_eq_true_eq, Checks.signed (by omega), Checks.signed small]
    omega)]
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

/-- Step loads the slice record of the next script. -/
theorem loads (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (self : r 5 = vm) (width : r 8 = 24) (read : Span p.readable vm 440)
    (write : Span p.writable vm 440) (lined : vm.toNat % 8 = 0)
    (index : readLE m (vm + 152) 8 = word n) (count : readLE m (vm + 136) 8 = word k)
    (small : k < 2 ^ 63) (more : n < k) (list : readLE m (vm + 128) 8 = table)
    (version : readLE m (vm + 80) 2 = 0)
    (row : Span p.readable (table + word (24 * n)) 24) (even : table.toNat % 8 = 0)
    (away : DisjointRead (vm + 168) 8 (table + word (24 * n)) 24)
    (slice : SliceAt m (table + word (24 * n)) text (word len) (word cap)) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 862, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + word 982 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 5 = 0 ∧ t.regs 9 = 0 ∧ t.regs 10 = 0 ∧ t.regs 7 = text ∧ t.regs 8 = word len ∧
        t.regs 6 = word cap ∧ t.mem = storeLE 8 m (vm + 168) 0 := by
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  have keep (o : Word) (fits : o.toNat + 8 ≤ 24) :
      readLE (storeLE 8 m (vm + 168) 0) (table + word (24 * n) + o) 8 =
        readLE m (table + word (24 * n) + o) 8 :=
    DisjointRead.read_store (by simpa using away.field o.toNat 8 fits) _ _
  obtain ⟨one, two, three⟩ := slice
  step_piece 862 60
  simp only [self, store64]
  refine putCode mapped ex (Spend.rvSlot write lined (by decide) (by decide) (by decide))
    fun mapped => ?_
  rv_block mapped 60
  simp (disch := decide) only [self, DisjointRead.read_field, index, count]
  refine ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, Checks.signed small, Checks.signed (by omega)]
    omega)]
  rv_block mapped 60
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)]
  rv_block mapped 60
  simp (disch := decide) only [self, width, DisjointRead.read_field, list, version]
  have half : DataAccess p.readable (vm + 80) 2 :=
    ⟨by
      have := (slot 80 (by decide) (by decide)).1
      omega, read.field 80 2 (by decide)⟩
  have flip (o : Word) : word n * 24 + (table + o) = table + word (24 * n) + o := by
    rw [← BitVec.add_assoc, BitVec.add_comm _ table, row_place]
  have flip0 : word n * 24 + table = table + word (24 * n) := by
    rw [BitVec.add_comm, row_place]
  have keep0 := keep 0 (by decide)
  rw [show table + word (24 * n) + 0 = table + word (24 * n) from BitVec.add_zero _] at keep0 one
  have slot0 := row_slot row even 0 (by decide) (by decide)
  rw [show table + word (24 * n) + 0 = table + word (24 * n) from BitVec.add_zero _] at slot0
  simp only [flip0, flip, keep0, keep 8 (by decide), keep 16 (by decide)]
  refine ⟨slot _ (by decide) (by decide), half, slot0, row_slot row even 8 (by decide) (by decide),
    row_slot row even 16 (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped 60
  subst eq
  rw [BitVec.add_assoc] at two three
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, one, two, three, rfl⟩

end Stepping

end BtcLean.Impl.ISA.RV64.Loop
