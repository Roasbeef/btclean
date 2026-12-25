import BtcLean.Impl.ISA.LoopChecks
import BtcLean.Impl.ISA.X86.LoopDispatch
import BtcLean.Impl.ISA.X86.LoopErrors
/-!
  # The code of btcd's x86-64 Step for one opcode

  Step reads one opcode with the tokenizer, passes it to executeOpcode, checks
  the size of the two stacks and counts the opcode. Then it looks for the end of
  the script. The frame has 240 bytes and the saved frame pointer.

  Checked claims:
  * Each block does what this module says, for every opcode and every state of
    the engine.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

/-- The frame of Step and its argument slot. -/
abbrev stepLayout : Layout := ⟨248, 8⟩

namespace Stepping

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs sp g vm : Word}
  {n k : Nat} {s : State}

/-- The memory after the stores at the entry. The frame starts at `sp`. -/
def saved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  puts m sp [(240, 8, r 5), (256, 8, r 0)]

/-- Step opens its frame and saves the engine. -/
theorem opened (code : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (write : UserSpan p.writable sp 264) (stack : r 4 = sp + 248)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 128).toNat) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64EngineStepBase + word 34 ∧ t.regs 4 = sp ∧
        (∀ k, k ≠ 4 → k ≠ 5 → k ≠ 12 → t.regs k = r k) ∧ t.mem = saved m sp r) := by
  x86_block code
  x86_norm [stack]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (Execute.above room)]
  x86_block code
  x86_norm [stack]
  refine store_next code ex (write.field 240 8 (by decide)) fun code => ?_
  x86_block code
  x86_norm [stack]
  refine store_next code ex (write.field 256 8 (by decide)) fun code => ?_
  refine ⟨(ex.2 34 (by decide)).1, _, .refl, rfl, ?_, fun k four five twelve => ?_, rfl⟩
  · simp only [put_apply, ↓reduceIte]
  · simp only [put_apply, four, five, twelve, ↓reduceIte]

/-- The address of the word that a CALL stores. -/
private theorem down : sp + 18446744073709551608#64 = sp - 8 := by
  rw [BitVec.sub_eq_add_neg]
  rfl

/-- There is a current script, so Step calls the tokenizer. -/
theorem asks (code : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep s.mem)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (user : Canonical p) (run : Runs (btcdAMD64EngineStepBase + word 34) sp g s)
    (self : s.regs 0 = vm) (read : RV64.Span p.readable vm 440)
    (index : readLE s.mem (vm + 152#64) 8 = word n)
    (count : readLE s.mem (vm + 136#64) 8 = word k)
    (less : n < k) (small : k < 2 ^ 63) (write : UserSpan p.writable sp 264)
    (below : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p s fun t =>
      Enters btcdAMD64NextBase (btcdAMD64EngineStepBase + word 165) sp g
        (puts s.mem sp [(232, 8, vm + 176)]) t ∧ t.regs 0 = vm + 176 := by
  have engine (off n : Nat) (le : off + n ≤ 440) := user.read (read.field off n le)
  have stack := run.stack
  refine from_pc run.pc ?_
  x86_block code 133
  x86_norm [self]
  refine ⟨engine 152 8 (by decide), engine 136 8 (by decide), ?_⟩
  rw [index, count, Tokenizer.word_signed small, Tokenizer.word_signed (by omega),
    ite_eq_right (by rw [decide_eq_true_eq]; omega)]
  x86_block code 133
  x86_block code
  x86_block code
  x86_norm [self, stack]
  refine store_next code ex (write.field 232 8 (by decide)) fun code => ?_
  x86_block code
  x86_norm [stack]
  rw [down]
  exact ⟨below, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- The tokenizer found an opcode, so Step calls executeOpcode. -/
theorem passes (code : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep s.mem)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (user : Canonical p) (run : Runs (btcdAMD64EngineStepBase + word 165) sp g s)
    (yes : s.regs 0 = 1) (area : UserSpan p.readable sp 264)
    (back : readLE s.mem (sp + word 256) 8 = vm) (read : RV64.Span p.readable vm 440)
    (below : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p s fun t =>
      Enters btcdAMD64ExecuteOpcodeBase (btcdAMD64EngineStepBase + word 331) sp g s.mem t ∧
        t.regs 0 = vm ∧ t.regs 3 = readLE s.mem (vm + 216) 8 ∧
        t.regs 1 = readLE s.mem (vm + 224) 8 ∧ t.regs 7 = readLE s.mem (vm + 232) 8 ∧
        t.regs 6 = readLE s.mem (vm + 240) 8 := by
  have engine (off n : Nat) (le : off + n ≤ 440) := user.read (read.field off n le)
  have stack := run.stack
  have back' : readLE s.mem (sp + 256#64) 8 = vm := back
  refine from_pc run.pc ?_
  x86_block code
  x86_norm [yes]
  rw [ite_eq_left (by decide)]
  x86_block code
  x86_norm [stack, back']
  rw [down]
  exact ⟨area.field 256 8 (by decide), engine 216 8 (by decide), engine 224 8 (by decide),
    engine 232 8 (by decide), engine 240 8 (by decide), below, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- executeOpcode returned an error, and Step returns it. -/
theorem stops (code : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep s.mem)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (run : Runs (btcdAMD64EngineStepBase + word 331) sp g s) (bad : s.regs 0 ≠ 0)
    (area : UserSpan p.readable sp 264)
    (canonical : (readLE s.mem (sp + word 248) 8).toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs (readLE s.mem (sp + word 248) 8) (sp + word 256) g t ∧
      t.regs 3 = s.regs 0 ∧ t.mem = s.mem := by
  have stack := run.stack
  refine from_pc run.pc ?_
  x86_block code
  x86_norm [stack]
  rw [ite_eq_left (by simpa using bad)]
  x86_block code
  x86_norm [stack]
  exact ⟨area.field 240 8 (by decide), area.field 248 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- The low half of a small number, as a signed number. -/
theorem low_half (few : n < 2 ^ 31) : (BitVec.truncate 32 (word n)).toInt = (n : Int) := by
  rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide), BitVec.toInt_ofNat',
    Int.bmod_eq_of_le (by omega) (by omega)]

/-- The depth of the two stacks as a signed number of 32 bits. -/
private theorem total (few : n + k < 2 ^ 31) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (word n + word k)))).toInt =
      ((n + k : Nat) : Int) := by
  rw [show word n + word k = word (n + k) from (BitVec.ofNat_add _ _).symm, ← low_half few]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

/-- The stacks are not too large. Step counts the opcode. -/
theorem counts (code : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep s.mem)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (user : Canonical p) (run : Runs (btcdAMD64EngineStepBase + word 331) sp g s)
    (good : s.regs 0 = 0) (area : UserSpan p.readable sp 264)
    (back : readLE s.mem (sp + word 256) 8 = vm) (read : RV64.Span p.readable vm 440)
    (write : RV64.Span p.writable vm 440)
    (main : readLE s.mem (vm + 296#64) 8 = word n) (alt : readLE s.mem (vm + 328#64) 8 = word k)
    (few : n + k ≤ 1000) :
    CheckedArrives p s fun t => Runs (btcdAMD64EngineStepBase + word 383) sp g t ∧
      t.regs 0 = vm ∧ ∃ x, t.mem = storeLE 8 s.mem (vm + 160) x := by
  have engine (off n : Nat) (le : off + n ≤ 440) := user.read (read.field off n le)
  have stack := run.stack
  have back' : readLE s.mem (sp + 256#64) 8 = vm := back
  refine from_pc run.pc ?_
  x86_block code
  x86_norm [good]
  rw [ite_eq_right (by decide)]
  x86_block code
  x86_norm [stack, back', main, alt]
  refine ⟨area.field 256 8 (by decide), engine 296 8 (by decide), engine 328 8 (by decide), ?_⟩
  rw [total (by omega), ite_eq_right (by
    rw [decide_eq_true_eq]
    change ¬(1000 : Int) < _
    omega)]
  x86_block code 383
  x86_norm [stack]
  exact ⟨⟨engine 160 8 (by decide), user.write (write.field 160 8 (by decide))⟩,
    by dsimp only; decide, _, .refl, ⟨rfl, stack, run.thread, run.low, run.high⟩, rfl, _, rfl⟩

/-- The stacks are too large. -/
theorem exceeds (code : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep s.mem)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (user : Canonical p) (run : Runs (btcdAMD64EngineStepBase + word 331) sp g s)
    (good : s.regs 0 = 0) (area : UserSpan p.readable sp 264)
    (back : readLE s.mem (sp + word 256) 8 = vm) (read : RV64.Span p.readable vm 440)
    (main : readLE s.mem (vm + 296#64) 8 = word n) (alt : readLE s.mem (vm + 328#64) 8 = word k)
    (many : 1000 < n + k) (small : n + k < 2 ^ 31) :
    CheckedArrives p s fun t => Runs (btcdAMD64EngineStepBase + word 1780) sp g t ∧
      t.mem = s.mem := by
  have engine (off n : Nat) (le : off + n ≤ 440) := user.read (read.field off n le)
  have stack := run.stack
  have back' : readLE s.mem (sp + 256#64) 8 = vm := back
  refine from_pc run.pc ?_
  x86_block code
  x86_norm [good]
  rw [ite_eq_right (by decide)]
  x86_block code
  x86_norm [stack, back', main, alt]
  refine ⟨area.field 256 8 (by decide), engine 296 8 (by decide), engine 328 8 (by decide), ?_⟩
  rw [total small, ite_eq_left (by
    rw [decide_eq_true_eq]
    change (1000 : Int) < _
    omega)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, stack, run.thread, run.low, run.high⟩, rfl⟩

/-- Step looks for the end of the script. -/
theorem looks (code : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep s.mem)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (user : Canonical p) (run : Runs (btcdAMD64EngineStepBase + word 383) sp g s)
    (self : s.regs 0 = vm) (read : RV64.Span p.readable vm 440)
    (clear : readLE s.mem (vm + 248#64) 8 = 0) (cursor : readLE s.mem (vm + 204#64) 4 = word n)
    (size : readLE s.mem (vm + 184#64) 8 = word k) (fits : k < 2 ^ 31) (inside : n ≤ k) :
    CheckedArrives p s fun t =>
      Runs (btcdAMD64EngineStepBase + word (if n < k then 1765 else 412)) sp g t ∧
        t.regs 0 = vm ∧ t.mem = s.mem := by
  have engine (off n : Nat) (le : off + n ≤ 440) := user.read (read.field off n le)
  have stack := run.stack
  refine from_pc run.pc ?_
  x86_block code 412
  x86_norm [self, clear]
  refine ⟨engine 248 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block code 412
  x86_norm [self, size, cursor]
  refine ⟨engine 184 8 (by decide), engine 204 4 (by decide), ?_⟩
  rw [low_half (by omega), low_half fits]
  by_cases less : n < k
  · rw [ite_eq_left (by rw [decide_eq_true_eq]; omega), ite_eq_left less]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, stack, run.thread, run.low, run.high⟩,
      self, rfl⟩
  · rw [ite_eq_right (by rw [decide_eq_true_eq]; omega), ite_eq_right less]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, stack, run.thread, run.low, run.high⟩,
      self, rfl⟩

/-- Step returns without an error, and the engine is not done. -/
theorem goes_on (code : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep s.mem)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (run : Runs (btcdAMD64EngineStepBase + word 1765) sp g s)
    (area : UserSpan p.readable sp 264)
    (canonical : (readLE s.mem (sp + word 248) 8).toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs (readLE s.mem (sp + word 248) 8) (sp + word 256) g t ∧
      t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ t.mem = s.mem := by
  have stack := run.stack
  refine from_pc run.pc ?_
  x86_block code
  x86_norm [stack]
  exact ⟨area.field 240 8 (by decide), area.field 248 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- From offset `off` Step returns the script error in RAX. -/
def Ends (off : Nat) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link : Word} {depth cost : Nat} {I : Word → Prop}
    {start first : Memory} {s : State},
    Linked p I start (btcdAMD64EngineStepBase, btcdAMD64EngineStep) → Canonical p →
    link.toNat < 2 ^ 47 →
    Kept p H stepLayout sp g depth I start first [(248, 8, link)] cost s.mem →
    Runs (btcdAMD64EngineStepBase + word off) sp g s →
    CheckedArrives p s fun u => Runs link (sp + word 256) g u ∧
      u.regs 3 = btcdAMD64ErrorITabBase ∧ u.mem = s.mem

/-- Decode the stores of an error block. -/
macro (name := stepFill) "step_fill" : tactic => `(tactic| (
  intro p H sp g link depth cost I start first s linked user deep h run
  have ex := linked.1
  have text := linked.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  refine Kept.put user h linked 208 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  refine Kept.put user h linked 216 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  refine Kept.put user h linked 224 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, _, _, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    rfl, rfl⟩))

/-- Decode the return of an error. -/
macro (name := stepEnd) "step_end" : tactic => `(tactic| (
  intro p H sp g link depth cost I start first s linked user canonical h run
  have ex := linked.1
  have text := linked.now h.frame
  dsimp only at text ex
  have back : readLE s.mem (sp + 248#64) 8 = link := h.holds (248, 8, link) (.head _)
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd, back]
  exact ⟨h.get user 240 8 (by decide), h.get user 248 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩))

/-- The error value for too many items. -/
theorem large_fills : Fills btcdAMD64EngineStepBase btcdAMD64EngineStep stepLayout 1780 1839
    208 := by step_fill

/-- Its return. -/
theorem large_ends : Ends 1839 := by step_end

/-- The error value for an open conditional at the end of a script. -/
theorem open_fills : Fills btcdAMD64EngineStepBase btcdAMD64EngineStep stepLayout 1685 1744
    208 := by step_fill

/-- Its return. -/
theorem open_ends : Ends 1744 := by step_end

end Stepping

end BtcLean.Impl.ISA.X86.Loop
