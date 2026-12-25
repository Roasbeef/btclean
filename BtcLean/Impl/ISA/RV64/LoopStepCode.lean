import BtcLean.Impl.ISA.RV64.LoopExecuteCode

/-!
  # The code of btcd's Step on RV64

  Step reads one opcode with the tokenizer, passes it to executeOpcode, checks
  the size of the two stacks and counts the opcode. Then it looks for the end of
  the script.

  Checked claims:
  * Each block does what this module says, for every opcode and every state of
    the engine.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

namespace Stepping

set_option hygiene false in
/-- Decode a stretch of Step. The numbers are its start and its length. -/
macro "step_piece " start:num len:num : tactic => `(tactic| (
  refine region_enter (isa_region btcdRV64EngineStep $start $len).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped $len))

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f vm ra : Word} {n k : Nat}

/-- Step opens its frame and saves the engine. -/
theorem opened (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (stack : r 2 = f + 256) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (f + 128).toNat)
    (write : Span p.writable f 272) (align : f.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + word 34 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
        t.regs 10 = r 10 ∧ t.mem = puts m f [(0, 8, r 1), (0, 8, r 1), (264, 8, r 10)] := by
  rw [show btcdRV64EngineStepBase = btcdRV64EngineStepBase + BitVec.ofNat 64 0 from rfl]
  step_piece 0 34
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by
    rw [decide_eq_true_eq, BitVec.add_assoc]
    exact room)]
  rv_block mapped
  frame_run mapped ex run write align [stack]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl⟩

/-- There is a current script, so Step calls the tokenizer. -/
theorem asks (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (stack : r 2 = f) (self : r 10 = vm) (read : Span p.readable vm 440)
    (lined : vm.toNat % 8 = 0) (index : readLE m (vm + 152) 8 = word n)
    (count : readLE m (vm + 136) 8 = word k) (less : n < k) (small : k < 2 ^ 63)
    (write : Span p.writable f 272) (align : f.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 34, r, m⟩ fun t =>
      t.pc = btcdRV64NextBase ∧ t.regs 1 = btcdRV64EngineStepBase + word 114 ∧
        t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 176 ∧
        t.mem = puts m f [(248, 8, vm + 176)] := by
  subst self
  step_piece 34 80
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (r 10 + o) 8 := Spend.rvSlot read lined fits (by decide) even
  refine ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
  rw [index, count, ite_eq_right (by
    rw [decide_eq_true_eq, Checks.signed small, Checks.signed (by omega)]
    omega)]
  rv_block mapped
  rv_block mapped
  rv_block mapped
  frame_run mapped ex run write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl⟩

/-- The tokenizer found an opcode, so Step calls executeOpcode. -/
theorem passes (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (stack : r 2 = f) (yes : r 10 = 1) (area : Span p.readable f 272) (align : f.toNat % 8 = 0)
    (saved : readLE m (f + word 264) 8 = vm) (read : Span p.readable vm 440)
    (lined : vm.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 114, r, m⟩ fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase ∧ t.regs 1 = btcdRV64EngineStepBase + word 214 ∧
        t.regs 2 = f ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧
        t.regs 11 = readLE m (vm + 216) 8 ∧ t.regs 12 = readLE m (vm + 224) 8 ∧
        t.regs 13 = readLE m (vm + 232) 8 ∧ t.regs 14 = readLE m (vm + 240) 8 ∧
        t.mem = m := by
  step_piece 114 100
  rw [yes, ite_eq_left (by decide)]
  rv_block mapped
  simp only [stack, show readLE m (f + 264) 8 = vm from saved]
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  subst eq
  exact ⟨Spend.rvSlot area align (by decide) (by decide) (by decide),
    slot _ (by decide) (by decide), slot _ (by decide) (by decide),
    slot _ (by decide) (by decide), slot _ (by decide) (by decide),
    _, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- executeOpcode returned an error, and Step returns it. -/
theorem stops (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (stack : r 2 = f) (bad : r 10 ≠ 0) (area : DataAccess p.readable f 8)
    (saved : readLE m f 8 = ra) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 214, r, m⟩ fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = f + 256 ∧ t.regs 27 = r 27 ∧ t.regs 11 = r 10 ∧
        t.mem = m := by
  refine region_enter (isa_region btcdRV64EngineStep 214 4).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  rw [ite_eq_left (by rwa [bne_iff_ne])]
  subst eq
  change CheckedArrives p ⟨btcdRV64EngineStepBase + word 1304, _, m⟩ _
  refine region_enter (isa_region btcdRV64EngineStep 1304 14).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  rw [stack, saved]
  exact ⟨area, rfl, rfl, trivial⟩

/-- A small number as a signed word. -/
theorem narrow (few : n < 2 ^ 31) : (((word n).truncate 32).signExtend 64 : Word) = word n := by
  rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide), BitVec.signExtend]
  rw [BitVec.toInt_ofNat', Int.bmod_eq_of_le (by omega) (by omega), BitVec.ofInt_natCast]

/-- The depth of the two stacks as a signed number. -/
theorem total (few : n + k < 2 ^ 31) :
    (((word n + word k).truncate 32).signExtend 64 : Word) = word (n + k) := by
  rw [show word n + word k = word (n + k) from (BitVec.ofNat_add _ _).symm, narrow few]

/-- The stacks are not too large. Step counts the opcode. -/
theorem counts (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (stack : r 2 = f) (good : r 10 = 0) (area : Span p.readable f 272) (align : f.toNat % 8 = 0)
    (saved : readLE m (f + word 264) 8 = vm) (read : Span p.readable vm 440)
    (write : Span p.writable vm 440) (lined : vm.toNat % 8 = 0)
    (main : readLE m (vm + 296) 8 = word n) (alt : readLE m (vm + 328) 8 = word k)
    (few : n + k ≤ 1000) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 214, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + word 250 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
        t.regs 5 = vm ∧ ∃ x, t.mem = storeLE 8 m (vm + 160) x := by
  step_piece 214 36
  rw [good, ite_eq_right (by decide)]
  rv_block mapped 36
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  simp only [stack, show readLE m (f + 264) 8 = vm from saved, main, alt]
  refine ⟨Spend.rvSlot area align (by decide) (by decide) (by decide),
    slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
  rw [total (by omega), ite_eq_right (by
    rw [decide_eq_true_eq, Checks.signed (by omega)]
    change ¬(1000 : Int) < _
    omega)]
  rv_block mapped 36
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  refine ⟨Spend.rvSlot write lined (by decide) (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, _, rfl⟩

/-- The stacks are too large. -/
theorem exceeds (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (stack : r 2 = f) (good : r 10 = 0) (area : Span p.readable f 272) (align : f.toNat % 8 = 0)
    (saved : readLE m (f + word 264) 8 = vm) (read : Span p.readable vm 440)
    (lined : vm.toNat % 8 = 0)
    (main : readLE m (vm + 296) 8 = word n) (alt : readLE m (vm + 328) 8 = word k)
    (many : 1000 < n + k) (small : n + k < 2 ^ 31) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 214, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + word 1250 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
        t.mem = m := by
  step_piece 214 36
  rw [good, ite_eq_right (by decide)]
  rv_block mapped 36
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  simp only [stack, show readLE m (f + 264) 8 = vm from saved, main, alt]
  refine ⟨Spend.rvSlot area align (by decide) (by decide) (by decide),
    slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
  rw [total small, ite_eq_left (by
    rw [decide_eq_true_eq, Checks.signed (by omega)]
    change (1000 : Int) < _
    omega)]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl⟩

/-- Step looks for the end of the script. -/
theorem looks (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (self : r 5 = vm) (read : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (clear : readLE m (vm + 248) 8 = 0) (cursor : readLE m (vm + 204) 4 = word n)
    (size : readLE m (vm + 184) 8 = word k) (fits : k < 2 ^ 31) (inside : n ≤ k) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 250, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + word (if n < k then 1236 else 272) ∧ t.regs 2 = r 2 ∧
        t.regs 27 = r 27 ∧ t.regs 5 = vm ∧ t.mem = m := by
  step_piece 250 22
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  rw [self]
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  rw [clear, ite_eq_right (by decide)]
  rv_block mapped 22
  simp only [self, cursor, size]
  rw [narrow (by omega), narrow fits]
  refine ⟨Spend.rvSlot read lined (by decide) (by decide) (by decide),
    slot _ (by decide) (by decide), ?_⟩
  subst eq
  by_cases less : n < k
  · rw [ite_eq_left (by
      rw [decide_eq_true_eq, Checks.signed (by omega), Checks.signed (by omega)]
      omega), ite_eq_left less]
    exact ⟨_, .refl, rfl, rfl, rfl, self, rfl⟩
  · rw [ite_eq_right (by
      rw [decide_eq_true_eq, Checks.signed (by omega), Checks.signed (by omega)]
      omega), ite_eq_right less]
    exact ⟨_, .refl, rfl, rfl, rfl, self, rfl⟩

/-- Step returns without an error, and the engine is not done. -/
theorem goes_on (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (stack : r 2 = f) (area : DataAccess p.readable f 8) (saved : readLE m f 8 = ra) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 1236, r, m⟩ fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = f + 256 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
        t.regs 11 = 0 ∧ t.mem = m := by
  step_piece 1236 14
  rw [stack, saved]
  exact ⟨area, rfl, rfl, trivial⟩

/-- After the last script Step returns without an error, and the engine is done. -/
theorem ends (image : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (run : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (stack : r 2 = f) (area : DataAccess p.readable f 8) (saved : readLE m f 8 = ra) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 1168, r, m⟩ fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = f + 256 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
        t.regs 11 = 0 ∧ t.mem = m := by
  step_piece 1168 14
  rw [stack, saved]
  exact ⟨area, rfl, rfl, trivial⟩

/-- From offset `off` the block stores an error value and calls the conversion,
which returns to offset `next`. -/
def Fills (off next : Nat) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory) (f : Word),
    Mapped btcdRV64EngineStepBase btcdRV64EngineStep m →
    TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size → r 2 = f →
    Span p.writable f 272 → f.toNat % 8 = 0 →
    CheckedArrives p ⟨btcdRV64EngineStepBase + word off, r, m⟩ fun t =>
      t.pc = btcdRV64ConvTTrampolineBase ∧
        t.regs 1 = btcdRV64EngineStepBase + word next ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
        t.regs 10 = btcdRV64ScriptErrorTypeBase ∧ t.regs 11 = f + word 224 ∧
        ∃ a b c, t.mem = puts m f [(224, 8, a), (232, 8, b), (240, 8, c)]

/-- After the conversion Step returns the interface of the error. -/
def Fails (off : Nat) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory) (f ra : Word),
    Mapped btcdRV64EngineStepBase btcdRV64EngineStep m →
    TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size → r 2 = f →
    DataAccess p.readable f 8 → readLE m f 8 = ra →
    CheckedArrives p ⟨btcdRV64EngineStepBase + word off, r, m⟩ fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = f + 256 ∧ t.regs 27 = r 27 ∧
        t.regs 11 = btcdRV64ErrorITabBase ∧ t.mem = m

/-- Decode the return of an error. -/
macro "rv_step_end " start:num len:num : tactic => `(tactic| (
  intro p r m f ra image run stack read link
  refine region_enter (isa_region btcdRV64EngineStep $start $len).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  rw [stack, link]
  subst eq
  exact ⟨read, rfl, rfl, trivial, rfl, trivial⟩))

/-- Decode the stores of an error block. -/
macro "rv_step_fill " start:num len:num : tactic => `(tactic| (
  intro p r m f image run stack write align
  refine region_enter (isa_region btcdRV64EngineStep $start $len).property image run
    (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped
  frame_run mapped ex run write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, _, _, _, rfl⟩))

/-- The error value for too many items. -/
theorem large_fills : Fills 1250 1284 := by rv_step_fill 1250 34

/-- Its return. -/
theorem large_fails : Fails 1284 := by rv_step_end 1284 20

/-- The error value for an open conditional at the end of a script. -/
theorem open_fills : Fills 1182 1216 := by rv_step_fill 1182 34

/-- Its return. -/
theorem open_fails : Fails 1216 := by rv_step_end 1216 20

end Stepping

end BtcLean.Impl.ISA.RV64.Loop
