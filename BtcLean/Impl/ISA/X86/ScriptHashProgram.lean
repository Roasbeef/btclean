import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.ScriptHashObject
import BtcLean.Script.Spend.WitnessProgram

/-!
  # The test for a witness program on x86-64

  IsWitnessProgram looks at the length and the first two bytes of a script.
  This is the path on which the script is not a witness program.

  Checked claims:
  * The function returns false exactly as the reference does, for both forms
    of script storage.
  * It writes only its own frame.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp guard back script data : Word} {r g : Nat → Word}
  {f : Flags} {code : List UInt8} {n : Nat}

/-- The entry of the function. -/
abbrev programEntry : Word := coreAMD64IsWitnessProgramBase

/-- What the prologue has saved. -/
def programSaved (guard back : Word) (g : Nat → Word) : List (Word × Nat × Word) :=
  [(24#64, 8, guard), (32#64, 8, g 3), (40#64, 8, g 5), (48#64, 8, g 12), (56#64, 8, g 13),
    (64#64, 8, g 14), (72#64, 8, back)]

/-- The prologue and the length of the script. -/
theorem programEnter (linked : Linked p m) (room : StackRoom p 0 80 0 sp)
    (top : r 4 = sp + 72#64) (obj : r 7 = script) (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 0) (0 + 80) (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 72#64) 8 = back)
    (read : UserSpan p.readable (script + 28#64) 4)
    (apart : DisjointRead (sp - BitVec.ofNat 64 0) (0 + 80) (script + 28#64) 4)
    (size : readLE m (script + 28#64) 4 = word n) (small : n < 2 ^ 32) :
    CheckedArrives p ⟨programEntry, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + (if 28 < n then 96 else 46) ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      t.regs 2 = word n ∧ t.regs 7 = script ∧ t.regs 0 = script ∧ t.regs 15 = r 15 ∧
      t.regs 5 = r 2 ∧ t.regs 6 = r 6 ∧ Changes (spots sp [(0#64, 72)]) m t.mem ∧
      Cells t.mem sp (programSaved guard back r)) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  have low := Counts.low small
  x86_steps 6 linked ex room [top, obj, StackReads.foreign away, canary]
  x86_steps 1 linked ex room [top, obj, StackReads.foreign apart, size, low, Counts.low28,
    Counts.value (show n < 2 ^ 64 by omega), Counts.inline (show n < 2 ^ 64 by omega)]
  refine ⟨by dsimp only; split <;> decide, _, .refl, ?_, rfl, rfl, rfl, obj, rfl, rfl, rfl, rfl,
    by dsimp only; spot_changes, ?_⟩
  · by_cases big : 28 < n <;> simp [big, Nat.not_le.mpr, Nat.not_lt.mp]
  simp only [Cells, programSaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  stack_reads
  simp only [link, and_self]

/-- Why a script is not a witness program. -/
def Misses (n : Nat) (a b : BitVec 8) : Prop :=
  n < 4 ∨ 42 < n ∨ (a ≠ 0 ∧ 15 < (a - 0x51).toNat) ∨ b.toNat + 2 ≠ n

/-- The size byte does not fit. -/
private theorem otherSize {b : BitVec 8} (small : n < 2 ^ 32) (ne : b.toNat + 2 ≠ n) :
    (BitVec.zeroExtend 64 b + 2#64 == word n) = false := by
  rw [beq_eq_false_iff_ne]
  intro eq
  have := congrArg BitVec.toNat eq
  rw [Counts.value (by omega)] at this
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat] at this
  omega

/-- The test for the opcode zero. -/
theorem zeroTest (a : BitVec 8) : (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.signExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 a)))) == 0#64) = (a == 0) := by
  bv_decide

/-- Subtraction as the machine does it. -/
theorem shifted (a : BitVec 8) : a - 0x51 = a + 175#8 := by
  bv_decide

/-- The test for the opcodes one to sixteen. -/
theorem rangeTest (a : BitVec 8) : (decide ((BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 a + 18446744073709551535#64)) <<< 56).toNat <
        (BitVec.zeroExtend 64 15#8 <<< 56).toNat) ||
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 a +
      18446744073709551535#64)) <<< 56 == BitVec.zeroExtend 64 15#8 <<< 56) =
    decide ((a + 175#8).toNat ≤ 15) := by
  revert a
  decide +kernel

/-- The tests on an inline script. -/
theorem programInline (linked : Linked p m) (len : r 2 = word n) (obj : r 7 = data)
    (same : r 0 = data) (small : n ≤ 28) (read : UserSpan p.readable data n)
    {a b : BitVec 8} (first : readLE m data 1 = a.zeroExtend 64)
    (second : readLE m (data + 1#64) 1 = b.zeroExtend 64) (miss : Misses n a b) :
    CheckedArrives p ⟨programEntry + 46, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 106 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 15 = r 15 ∧
      t.regs 1 = 0 ∧ t.mem = m) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  have low := Counts.low (n := n) (by omega)
  have low3 : BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) = 3#64 := by decide
  by_cases tiny : n < 4
  · have test := decide_eq_true (show n ≤ 3 by omega)
    x86_steps 2 linked ex linked [len, low, low3, Counts.value (show n < 2 ^ 64 by omega),
      Counts.upTo (n := n) (k := 3) (by omega) (by decide), test, ↓reduceIte] 106
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, rfl, rfl, rfl⟩
  · have test := decide_eq_false (show ¬ n ≤ 3 by omega)
    have r0 : UserSpan p.readable data 1 := by
      simpa using read.field 0 1 (by simpa using (show 1 ≤ n by omega))
    have r1 : UserSpan p.readable (data + 1#64) 1 := read.field 1 1 (by omega)
    x86_steps 2 linked ex linked [len, obj, same, first, second, low, low3,
      Counts.value (show n < 2 ^ 64 by omega),
      Counts.upTo (n := n) (k := 3) (by omega) (by decide), test, Bool.false_eq_true, ↓reduceIte]
    by_cases zero : a = 0
    · subst zero
      rw [zeroTest]
      simp only [beq_self_eq_true, ↓reduceIte]
      have other := otherSize (b := b) (n := n) (by omega) (by
        rcases miss with h | h | h | h
        · exact absurd h tiny
        · omega
        · exact absurd rfl h.1
        · exact h)
      x86_steps 2 linked ex linked [len, same, second, other, Bool.not_false, ↓reduceIte] 106
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, rfl, rfl, rfl⟩
    · have test : (a == 0) = false := beq_eq_false_iff_ne.mpr zero
      simp only [zeroTest, test, Bool.false_eq_true, ↓reduceIte]
      x86_steps 1 linked ex linked [rangeTest] 106
      by_cases range : (a + 175#8).toNat ≤ 15
      · have other := otherSize (b := b) (n := n) (by omega) (by
          rcases miss with h | h | h | h
          · exact absurd h tiny
          · omega
          · exact absurd range (by have := h.2; rw [shifted] at this; omega)
          · exact h)
        simp only [range, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        x86_steps 1 linked ex linked [len, same, second, other, Bool.not_false, ↓reduceIte] 106
        exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [range, decide_false, Bool.not_false, ↓reduceIte]
        exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, rfl, rfl, rfl⟩

/-- The length test of the other storage form. -/
theorem farTest (small : n < 2 ^ 31) : (decide ((BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (word (n + 29) +
        18446744073709551583#64))))).toNat < (BitVec.zeroExtend 64 (BitVec.truncate 32
          38#64)).toNat) ||
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (word (n + 29) + 18446744073709551583#64)))) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 38#64)) = decide (4 ≤ n ∧ n ≤ 42) := by
  by_cases tiny : n < 4
  · interval_cases n <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have shift : word (k + 4 + 29) + 18446744073709551583#64 = word k := by
      rw [show k + 4 + 29 = k + 33 by omega, ← Counts.add, BitVec.add_assoc]
      exact BitVec.add_zero _
    have low : BitVec.zeroExtend 64 (BitVec.truncate 32 38#64) = 38#64 := by decide
    rw [shift, Counts.low (by omega), Counts.low (by omega), low, Counts.value (by omega),
      Counts.upTo (by omega) (by decide), decide_eq_decide]
    omega

/-- The length without its bias. -/
theorem farSize (small : n < 2 ^ 31) : BitVec.zeroExtend 64 (BitVec.truncate 32
    (word (n + 29) + 18446744073709551587#64)) = word n := by
  rw [Counts.unbias, Counts.low (by omega)]

/-- The tests on a script behind a pointer. -/
theorem programFar (linked : Linked p m) (len : r 2 = word (n + 29)) (obj : r 7 = script)
    (ptr : readLE m script 8 = data) (own : UserSpan p.readable script 8) (small : n < 2 ^ 31)
    (read : UserSpan p.readable data n)
    {a b : BitVec 8} (first : readLE m data 1 = a.zeroExtend 64)
    (second : readLE m (data + 1#64) 1 = b.zeroExtend 64) (miss : Misses n a b) :
    CheckedArrives p ⟨programEntry + 96, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 106 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 15 = r 15 ∧
      t.regs 1 = 0 ∧ t.mem = m) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  x86_steps 1 linked ex linked [len, farTest small]
  by_cases range : 4 ≤ n ∧ n ≤ 42
  · simp only [range, and_self, decide_true, ↓reduceIte]
    have r0 : UserSpan p.readable data 1 := by
      simpa using read.field 0 1 (by simpa using (show 1 ≤ n by omega))
    have r1 : UserSpan p.readable (data + 1#64) 1 := read.field 1 1 (by omega)
    x86_steps 1 linked ex linked [obj, ptr, first, second]
    by_cases zero : a = 0
    · subst zero
      rw [zeroTest]
      simp only [beq_self_eq_true, ↓reduceIte]
      have other := otherSize (b := b) (n := n) (by omega) (by
        rcases miss with h | h | h | h
        · omega
        · omega
        · exact absurd rfl h.1
        · exact h)
      x86_steps 2 linked ex linked [len, second, farSize small, other, Bool.not_false,
        ↓reduceIte] 106
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, rfl, rfl, rfl⟩
    · have test : (a == 0) = false := beq_eq_false_iff_ne.mpr zero
      simp only [zeroTest, test, Bool.false_eq_true, ↓reduceIte]
      x86_steps 1 linked ex linked [rangeTest] 106
      by_cases range : (a + 175#8).toNat ≤ 15
      · have other := otherSize (b := b) (n := n) (by omega) (by
          rcases miss with h | h | h | h
          · omega
          · omega
          · exact absurd range (by have := h.2; rw [shifted] at this; omega)
          · exact h)
        simp only [range, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        x86_steps 1 linked ex linked [len, second, farSize small, other, Bool.not_false,
          ↓reduceIte] 106
        exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [range, decide_false, Bool.not_false, ↓reduceIte]
        exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [range, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex linked [len] 106
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, rfl, rfl, rfl⟩

/-- The epilogue with the result `w`. -/
theorem programLeave (linked : Linked p m) (room : StackRoom p 0 80 0 sp) {w : Word}
    (top : r 4 = sp) (value : r 1 = w) (low : (w.truncate 32).zeroExtend 64 = w)
    (s15 : r 15 = g 15)
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE m (fs + 40#64) 8 = guard)
    (cells : Cells m sp (programSaved guard back g)) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨programEntry + 106, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp + 80#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 0 = w) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  simp only [Cells, programSaved, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true] at cells
  obtain ⟨saved, s3, s5, s12, s13, s14, link⟩ := cells
  x86_steps 1 linked ex room [top, value, saved, canary, BitVec.sub_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, value,
    s3, s12, s13, s14, s15, s5, link, calleeSaved_all]
  refine ⟨room.load _ 8 (by decide), room.load _ 8 (by decide), room.load _ 8 (by decide),
    room.load _ 8 (by decide), room.load _ 8 (by decide), room.load _ 8 (by decide), user,
    trivial, trivial, ?_⟩
  simp [low]

/-- The reference gives a reason. -/
private theorem misses (none : Script.witnessProgram? code = none) (two : 1 < code.length) :
    Misses code.length code[0].toBitVec code[1].toBitVec := by
  match code, two with
  | a :: b :: rest, _ =>
    rw [Script.witnessProgram?] at none
    split at none
    · exact nomatch none
    · next fails =>
      change Misses _ a.toBitVec b.toBitVec
      by_contra hit
      simp only [Misses, not_or, not_and, not_lt, ne_eq, not_not] at hit
      obtain ⟨low, high, kind, size⟩ := hit
      have fits : b.toBitVec.toNat = b.toNat := rfl
      refine fails ⟨low, high, ?_, by omega⟩
      · by_cases zero : a = 0
        · exact .inl zero
        · have range := kind fun eq => zero (UInt8.toBitVec_inj.mp eq)
          rw [shifted, BitVec.toNat_add] at range
          have word_ : a.toBitVec.toNat = a.toNat := rfl
          rw [word_, show (175#8).toNat = 175 from rfl] at range
          have := a.toNat_lt
          exact .inr (by omega)

/-- The bytes in memory give the same reason. -/
private theorem why (none : Script.witnessProgram? code = none)
    (own : ScriptAt p m script data code) :
    Misses code.length (m data) (m (data + 1#64)) := by
  by_cases tiny : code.length < 4
  · exact .inl tiny
  · have one := slice_byte own.bytes (i := 0) (by omega)
    have two := slice_byte own.bytes (i := 1) (by omega)
    rw [show data + word 0 = data by simp [word]] at one
    rw [one, show data + 1#64 = data + word 1 from rfl, two]
    exact misses none (by omega)

/-- After the tests the function returns. -/
private theorem finish {u t : State} (linked : Linked p u.mem) (room : StackRoom p 0 80 0 sp)
    (tls : UserSpan p.readable (fs + 40#64) 8) (away : Apart (sp, 80) (fs + 40#64, 8))
    (canary : readLE m (fs + 40#64) 8 = guard) (user : back.toNat < 2 ^ 47)
    (keep : Changes [(sp, 80)] m u.mem) (cells : Cells u.mem sp (programSaved guard back r))
    (at_ : t.pc = programEntry + 106 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 15 = r 15 ∧
      t.regs 1 = 0 ∧ t.mem = u.mem) :
    CheckedArrives p t (fun t => t.pc = back ∧ t.fsBase = fs ∧ t.regs 4 = sp + 80#64 ∧
      (∀ j ∈ calleeSaved, t.regs j = r j) ∧ t.regs 0 = 0 ∧ Changes [(sp, 80)] m t.mem) := by
  obtain ⟨pc, regs, flags, mem, fs'⟩ := t
  obtain ⟨pc', tls', top', s15, value, same⟩ := at_
  dsimp only at pc' tls' top' s15 value same
  subst pc' tls' same
  obtain ⟨start, x, path, pc, top, saved, tls'', mem', result⟩ := programLeave (f := flags)
    linked room top' value (by decide) s15 tls ((frameKeeps keep away).trans canary) cells user
  exact ⟨start, x, path, pc, tls'', top, saved, result, mem' ▸ keep⟩

/-- The function returns false exactly as the reference does. -/
theorem programFalse (linked : Linked p m) (room : StackRoom p 0 80 0 sp)
    (top : r 4 = sp + 72#64) (obj : r 7 = script) (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : Apart (sp, 80) (fs + 40#64, 8))
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 72#64) 8 = back)
    (user : back.toNat < 2 ^ 47) (own : ScriptAt p m script data code)
    (apart : Apart (sp, 80) (script, 32)) (clear : Apart (sp, 80) (data, code.length))
    (none : Script.witnessProgram? code = none) :
    CheckedArrives p ⟨programEntry, r, f, m, fs⟩ (fun t => t.pc = back ∧ t.fsBase = fs ∧
      t.regs 4 = sp + 80#64 ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧ t.regs 0 = 0 ∧
      Changes [(sp, 80)] m t.mem) := by
  have small := own.small
  have sub : sp - BitVec.ofNat 64 0 = sp := BitVec.sub_zero _
  have gap : DisjointRead (sp - BitVec.ofNat 64 0) (0 + 80) (script + 28#64) 4 := by
    rw [sub]
    exact (apart.mono_right (.at_ (s := (script, 32)) 28#64 4 (by simp))).reads
  have guardGap : DisjointRead (sp - BitVec.ofNat 64 0) (0 + 80) (fs + 40#64) 8 := by
    rw [sub]
    exact away.reads
  have r28 := own.objectRead.field 28 4 (by decide)
  rcases own.object with ⟨size, inline, rfl⟩ | ⟨size, ptr⟩
  · obtain ⟨start, u, path, pc, tls', top', len, obj', same, r15, -, -, keep, cells⟩ :=
      programEnter (f := f) linked room top obj tls guardGap canary link r28 gap size (by omega)
    obtain ⟨pc', regs, flags, mem, fs'⟩ := u
    dsimp only at pc tls' top' len obj' same r15 keep cells
    subst pc tls'
    replace keep := frameSlots (n := 80) keep (by decide)
    have at_ := own.frame keep apart clear
    have linked' := linked.trace path
    rw [ite_eq_right (by omega)] at path
    obtain ⟨-, w, path', pc2, tls2, top2, s15, r1, mem2⟩ := programInline (f := flags)
      linked' len obj' same inline at_.read (Btcd.RiscV.readByte ..) (Btcd.RiscV.readByte ..)
      (why none at_)
    obtain ⟨-, x, path'', rest⟩ := finish (u := ⟨0, regs, flags, mem, fs'⟩) linked' room tls away
      canary user keep cells ⟨pc2, tls2, top2.trans top', s15.trans r15, r1, mem2⟩
    exact ⟨start, x, (path.trans path').trans path'', rest⟩
  · obtain ⟨start, u, path, pc, tls', top', len, obj', same, r15, -, -, keep, cells⟩ :=
      programEnter (f := f) linked room top obj tls guardGap canary link r28 gap size (by omega)
    obtain ⟨pc', regs, flags, mem, fs'⟩ := u
    dsimp only at pc tls' top' len obj' same r15 keep cells
    subst pc tls'
    replace keep := frameSlots (n := 80) keep (by decide)
    have at_ := own.frame keep apart clear
    have linked' := linked.trace path
    rw [ite_eq_left (by omega)] at path
    have ptr' := (frameKeeps keep (apart.mono_right (.head (k := 8) (by decide)))).trans ptr
    obtain ⟨-, w, path', pc2, tls2, top2, s15, r1, mem2⟩ := programFar (f := flags)
      linked' len obj' ptr' (by simpa using own.objectRead.field 0 8 (by decide))
      (by omega) at_.read (Btcd.RiscV.readByte ..) (Btcd.RiscV.readByte ..) (why none at_)
    obtain ⟨-, x, path'', rest⟩ := finish (u := ⟨0, regs, flags, mem, fs'⟩) linked' room tls away
      canary user keep cells ⟨pc2, tls2, top2.trans top', s15.trans r15, r1, mem2⟩
    exact ⟨start, x, (path.trans path').trans path'', rest⟩

end BtcLean.Impl.ISA.X86.ScriptHash
