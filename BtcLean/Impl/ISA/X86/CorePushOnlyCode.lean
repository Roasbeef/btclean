import BtcLean.Impl.ISA.X86.ScriptHashProgram

/-!
  # The code of IsPushOnly on x86-64

  IsPushOnly finds the first byte of the script and jumps to a loop. The
  loop reads one token at a time with GetScriptOp. It stops with the value
  zero at a token that cannot be read or that is not a push, and with the
  value one at the end of the script.

  Checked claims:
  * The machine steps of both functions around the calls of the reader.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp guard back obj data at_ : Word} {r g : Nat → Word}
  {f : Flags} {n k : Nat}

/-- The entry of IsPushOnly. -/
abbrev pushEntry : Word := coreAMD64IsPushOnlyBase

/-- The entry of the loop. -/
abbrev pushFrom : Word := coreAMD64IsPushOnlyFromBase

/-- What the loop keeps on the stack. -/
def pushSaved (guard back : Word) (g : Nat → Word) : List (Word × Nat × Word) :=
  [(24#64, 8, guard), (40#64, 8, g 3), (48#64, 8, g 5), (56#64, 8, back)]

/-- The first function finds the script bytes. -/
theorem pushFront (linked : Linked p m) (room : StackRoom p 4032 64 0 sp)
    (top : r 4 = sp + 56#64) (arg : r 7 = obj) (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4032) (4032 + 64) (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (own : Core.Storage m obj data n)
    (read : UserSpan p.readable obj 32) (small : n ≤ 1048576)
    (apart : DisjointRead (sp - BitVec.ofNat 64 4032) (4032 + 64) obj 32) :
    CheckedArrives p ⟨pushEntry, r, f, m, fs⟩ (fun t =>
      t.pc = pushFrom ∧ t.fsBase = fs ∧ t.regs 4 = sp + 56#64 ∧ t.regs 7 = obj ∧
      t.regs 6 = data ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      Changes (spots sp [(40#64, 8)]) m t.mem) := by
  have ex := (linked .pushOnly).2
  replace linked := (linked .pushOnly).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  subst arg
  have r28 : UserSpan p.readable (r 7 + 28#64) 4 := read.field 28 4 (by decide)
  have r0 : UserSpan p.readable (r 7) 8 := by simpa using read.field 0 8 (by decide)
  have a28 := apart.field 28 4 (by decide)
  have a0 : DisjointRead (sp - BitVec.ofNat 64 4032) (4032 + 64) (r 7) 8 := by
    simpa using apart.field 0 8 (by decide)
  x86_steps 2 linked ex room [top, StackReads.foreign away, canary]
  rcases own with ⟨size, short, rfl⟩ | ⟨size, ptr⟩
  · have size : readLE m (r 7 + 28#64) 4 = word n := size
    x86_norm [StackReads.foreign a28, size, Counts.low (n := n) (by omega), Counts.low28,
      Counts.value (show n < 2 ^ 64 by omega), Counts.inline (show n < 2 ^ 64 by omega), short,
      decide_true, ↓reduceIte]
    x86_steps 2 linked ex room [StackReads.foreign away, canary, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl,
      by simp [calleeSaved, put_apply], by dsimp only; spot_changes⟩
  · have size : readLE m (r 7 + 28#64) 4 = word (n + 29) := size
    x86_norm [StackReads.foreign a28, size, Counts.low (n := n + 29) (by omega), Counts.low28,
      Counts.value (show n + 29 < 2 ^ 64 by omega), Counts.inline (show n + 29 < 2 ^ 64 by omega),
      Counts.biased, Bool.false_eq_true, ↓reduceIte]
    x86_steps 2 linked ex room [StackReads.foreign a0, ptr, StackReads.foreign away, canary,
      beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl,
      by simp [calleeSaved, put_apply], by dsimp only; spot_changes⟩

/-- The loop starts at the first byte. -/
theorem pushEnter (linked : Linked p m) (room : StackRoom p 4032 64 0 sp)
    (top : r 4 = sp + 56#64) (arg : r 7 = obj) (begin_ : r 6 = data)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4032) (4032 + 64) (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 56#64) 8 = back) :
    CheckedArrives p ⟨pushFrom, r, f, m, fs⟩ (fun t =>
      t.pc = pushFrom + 82 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = obj ∧
      t.regs 3 = sp + 20#64 ∧ (∀ j ∈ [12, 13, 14, 15], t.regs j = r j) ∧
      Changes (spots sp [(8#64, 48)]) m t.mem ∧ readLE t.mem (sp + 8#64) 8 = data ∧
      Cells t.mem sp (pushSaved guard back r)) := by
  have ex := (linked .pushOnlyFrom).2
  replace linked := (linked .pushOnlyFrom).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  x86_steps 5 linked ex room [top, arg, begin_, StackReads.foreign away, canary] 82
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl,
    by simp [put_apply], by dsimp only; spot_changes, ?_, ?_⟩
  · stack_reads
  simp only [Cells, pushSaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  stack_reads
  simp only [link, and_self]

/-- Two positions of the script compare like their offsets. -/
private theorem positions (fits : data.toNat + n < 2 ^ 64) (inside : k ≤ n) :
    decide ((data + word k).toNat < (data + word n).toNat) = decide (k < n) := by
  have one : (word k).toNat = k := Counts.value (by omega)
  have two : (word n).toNat = n := Counts.value (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_add, one, two, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), decide_eq_decide]
  omega

/-- A cleared register. -/
private theorem zeroWord : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide

/-- The value for success. -/
private theorem oneWord : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := by decide

/-- The distance of the call. -/
private theorem toReader : coreAMD64IsPushOnlyFromBase + 18446744073709550672#64 =
    coreAMD64GetOpBase := by decide

/-- The opcode is compared as a signed number. -/
private theorem pushTest {op : Nat} (byte : op < 256) :
    decide ((BitVec.truncate 32 96#64).toInt < (BitVec.truncate 32 (word op)).toInt) =
      decide (96 < op) := by
  have all : ∀ i : Fin 256, decide ((BitVec.truncate 32 96#64).toInt <
      (BitVec.truncate 32 (word i.val)).toInt) = decide (96 < i.val) := by decide +kernel
  exact all ⟨op, byte⟩

/-- The size without its bias, as the machine extends it. -/
private theorem unbiased (small : n ≤ 1048576) : BitVec.signExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (word (n + 29) + 18446744073709551587#64)))) =
      word n := by
  rw [Counts.unbias, Counts.low (by omega)]
  have top : (word n).toNat = n := Counts.value (by omega)
  have bound : (word n).ult 1048577#64 = true := by simp [BitVec.ult, top]; omega
  generalize word n = x at bound
  bv_decide

/-- The script ends or its next token is read. -/
theorem pushHead (linked : Linked p m) (room : StackRoom p 4032 64 0 sp) (top : r 4 = sp)
    (r5 : r 5 = obj) (r3 : r 3 = sp + 20#64) (own : Core.Storage m obj data n)
    (read : UserSpan p.readable obj 32) (small : n ≤ 1048576) (inside : k ≤ n)
    (fits : data.toNat + n < 2 ^ 64) (cursor : readLE m (sp + 8#64) 8 = data + word k) :
    CheckedArrives p ⟨pushFrom + 82, r, f, m, fs⟩ (fun t =>
      if k = n then t.pc = pushFrom + 115 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 0 = 1 ∧
        (∀ j ∈ [12, 13, 14, 15], t.regs j = r j) ∧ t.mem = m
      else Calling sp fs r m coreAMD64GetOpBase (pushFrom + 71) t ∧ t.regs 7 = sp + 8#64 ∧
        t.regs 2 = sp + 20#64 ∧ t.regs 1 = 0 ∧ t.regs 6 = data + word n) := by
  have ex := (linked .pushOnlyFrom).2
  replace linked := (linked .pushOnlyFrom).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  subst r5
  have r28 : UserSpan p.readable (r 5 + 28#64) 4 := read.field 28 4 (by decide)
  have r0 : UserSpan p.readable (r 5) 8 := by simpa using read.field 0 8 (by decide)
  have test := positions fits inside
  rcases own with ⟨size, short, rfl⟩ | ⟨size, ptr⟩
  · have size : readLE m (r 5 + 28#64) 4 = word n := size
    x86_steps 1 linked ex room [top, cursor, size, Counts.low (n := n) (by omega), Counts.low28,
      Counts.value (show n < 2 ^ 64 by omega), Counts.inline (show n < 2 ^ 64 by omega), short,
      decide_true, ↓reduceIte]
    x86_steps 1 linked ex room [top]
    rw [BitVec.add_comm (word n), test]
    by_cases last : k = n
    · subst last
      have test : decide (k < k) = false := by simp
      simp only [test, Bool.not_false, ↓reduceIte]
      x86_steps 1 linked ex room [top] 115
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, top, oneWord,
        by simp [put_apply], rfl⟩
    · have test : decide (k < n) = true := decide_eq_true (by omega)
      simp only [test, last, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      x86_steps 1 linked ex room [top, r3]
      exact ⟨by dsimp only; decide, _, .refl, ⟨toReader, rfl,
        by rw [linkSlot_eq], by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩,
        rfl, rfl, zeroWord, rfl⟩
  · have size : readLE m (r 5 + 28#64) 4 = word (n + 29) := size
    x86_steps 1 linked ex room [top, cursor, size, Counts.low (n := n + 29) (by omega),
      Counts.low28, Counts.value (show n + 29 < 2 ^ 64 by omega),
      Counts.inline (show n + 29 < 2 ^ 64 by omega), Counts.biased, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, ptr]
    rw [unbiased small, BitVec.add_comm (word n), test]
    by_cases last : k = n
    · subst last
      have test : decide (k < k) = false := by simp
      simp only [test, Bool.false_eq_true, ↓reduceIte]
      x86_steps 1 linked ex room [top] 115
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, top, oneWord,
        by simp [put_apply], rfl⟩
    · have test : decide (k < n) = true := decide_eq_true (by omega)
      simp only [test, last, ↓reduceIte]
      x86_steps 1 linked ex room [top, r3]
      exact ⟨by dsimp only; decide, _, .refl, ⟨toReader, rfl,
        by rw [linkSlot_eq], by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩,
        rfl, rfl, zeroWord, rfl⟩

/-- The result of the reader is tested. -/
theorem pushRead (linked : Linked p m) (room : StackRoom p 4032 64 0 sp) (top : r 4 = sp)
    {op : Nat} (byte : op < 256) (got : r 0 = 0 ∨ r 0 = 1)
    (code : readLE m (sp + 20#64) 4 = word op) :
    CheckedArrives p ⟨pushFrom + 71, r, f, m, fs⟩ (fun t =>
      t.fsBase = fs ∧ t.regs 4 = sp ∧ t.mem = m ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      if r 0 = 1 ∧ op ≤ 0x60 then t.pc = pushFrom + 82
      else t.pc = pushFrom + 115 ∧ t.regs 0 = 0) := by
  have ex := (linked .pushOnlyFrom).2
  replace linked := (linked .pushOnlyFrom).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  rcases got with zero | one
  · x86_steps 1 linked ex room [top, zero, show (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.signExtend 64 (BitVec.truncate 8 0#64))) == 0#64) = true by decide, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, fun _ _ => rfl,
      by simp [show (0#64 : Word) ≠ 1#64 by decide, zero]⟩
  · x86_steps 1 linked ex room [top, one, show (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.signExtend 64 (BitVec.truncate 8 1#64))) == 0#64) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [top, code]
    rw [pushTest byte]
    by_cases large : 96 < op
    · simp only [decide_eq_true large, ↓reduceIte]
      x86_steps 1 linked ex room [top] 115
      exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, by simp [calleeSaved, put_apply],
        by
          rw [ite_eq_right (show ¬ op ≤ 96 by omega)]
          exact ⟨by dsimp only, zeroWord⟩⟩
    · simp only [decide_eq_false large, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, fun _ _ => rfl,
        by rw [ite_eq_left (show op ≤ 96 by omega)]⟩

/-- The common exit. -/
theorem pushDone (linked : Linked p m) (room : StackRoom p 4032 64 0 sp) (top : r 4 = sp)
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE m (fs + 40#64) 8 = guard)
    (user : back.toNat < 2 ^ 47)
    (saved : Cells m sp (pushSaved guard back g))
    (rest : ∀ j ∈ [12, 13, 14, 15], r j = g j) :
    CheckedArrives p ⟨pushFrom + 115, r, f, m, fs⟩ (fun t =>
      t.pc = back ∧ t.regs 4 = sp + 64#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧
      t.fsBase = fs ∧ t.regs 0 = r 0 ∧ t.mem = m) := by
  have ex := (linked .pushOnlyFrom).2
  replace linked := (linked .pushOnlyFrom).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  simp only [Cells, pushSaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at saved
  obtain ⟨c0, c1, c2, c3⟩ := saved
  x86_steps 2 linked ex room [top, canary, c0, c1, c2, c3, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, trivial, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at rest
  rw [calleeSaved_all]
  exact ⟨rfl, rfl, rest⟩

end BtcLean.Impl.ISA.X86.ScriptHash
