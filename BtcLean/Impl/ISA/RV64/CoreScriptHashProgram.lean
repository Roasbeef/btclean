import BtcLean.Impl.ISA.Cells
import BtcLean.Impl.ISA.Core.WitnessShape
import BtcLean.Impl.ISA.RV64.CoreCallSite
import BtcLean.Impl.ISA.RV64.CoreCounts
import BtcLean.Impl.ISA.RV64.CoreEvalLinked
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreScriptHashObject
import BtcLean.Impl.ISA.RV64.CoreWalk

/-!
  # The test for a witness program on RV64

  IsWitnessProgram looks at the length and the first two bytes of a script.
  This is the path on which the script is not a witness program.

  Checked claims:
  * The function returns false exactly as the reference does, for both forms
    of script storage.
  * It writes only its own frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead put_apply)
open BtcLean.Impl.ISA.Core (Misses misses shifted)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked)
open CoreSha (saved)
open CoreSpend hiding Linked
open StackBlock (spots spots_cover)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp cell guard back script data : Word} {r g : Nat → Word}
  {code : List UInt8} {n : Nat}

/-- The entry of the function. -/
abbrev programEntry : Word := coreRV64IsWitnessProgramBase

/-- The table entry of the stack guard, relative to the function. -/
theorem programGuard : programEntry + 7016532#64 = guardSlot := by decide

/-- What the prologue has saved. -/
def programSaved (guard back : Word) (g : Nat → Word) : List (Word × Nat × Word) :=
  [(24#64, 8, guard), (40#64, 8, g 21), (48#64, 8, g 20), (56#64, 8, g 19), (64#64, 8, g 18),
    (72#64, 8, g 9), (80#64, 8, g 8), (88#64, 8, back)]

/-- The callee-saved registers that the function does not write on this
path. -/
def programRest : List Nat := [3, 4, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The callee-saved registers that the function never writes. -/
def programOwn : List Nat := [3, 4, 22, 23, 24, 25, 26, 27]

/-- The prologue and the length of the script. -/
theorem programEnter (linked : Linked p m) (room : Room p 0 96 0 sp)
    (top : r 2 = sp + 96#64) (obj : r 10 = script) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 0) (0 + 96) cell guard)
    (own : ScriptAt p m script data code) (apart : Apart (sp, 96) (script, 32))
    (size : readLE m (script + 28#64) 4 = word n) (small : n < 2 ^ 31) :
    CheckedArrives p ⟨programEntry, r, m⟩ fun t =>
      t.pc = programEntry + (if 28 < n then 90 else 42) ∧ t.regs 2 = sp ∧
      t.regs 14 = word n ∧ t.regs 10 = script ∧ t.regs 15 = script ∧ t.regs 8 = cell ∧
      t.regs 9 = r 12 ∧ t.regs 11 = r 11 ∧ (∀ j ∈ programRest, t.regs j = r j) ∧
      Changes (spots sp [(24#64, 72)]) m t.mem ∧
      Cells t.mem sp (programSaved guard back r) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  have s1 := seen.slotRead
  have s2 := seen.read
  have r28 := field_access own.objectRead own.even 28#64 4 (by decide) (by decide)
  have gap : DisjointRead (sp - BitVec.ofNat 64 0) (0 + 96) (script + 28#64) 4 := by
    rw [show sp - BitVec.ofNat 64 0 = sp from BitVec.sub_zero _]
    exact (apart.mono_right (.at_ (s := (script, 32)) 28#64 4 (by simp))).reads
  rv_steps 9 linked ex room [top, obj, link, programGuard, seen.slot, seen.value, size,
    X86.StackReads.foreign seen.gap, X86.StackReads.foreign seen.slotGap,
    X86.StackReads.foreign gap,
    X86.Counts.signed (n := n) (by omega), X86.Counts.value (show n < 2 ^ 64 by omega)]
  refine ⟨_, .refl, ?_, rfl, rfl, obj, rfl, rfl, rfl, rfl, by simp [programRest, put_apply],
    by rv_spots, ?_⟩
  · by_cases big : 28 < n <;> simp [big]
  simp only [Cells, programSaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  rv_norm [and_self]

/-- The registers that the tests do not write. -/
def programQuiet : List Nat := 2 :: 8 :: programRest

/-- The size byte does not fit. -/
private theorem otherSize {b : BitVec 8} (small : n < 2 ^ 32) (ne : b.toNat + 2 ≠ n) :
    (word n != BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b + 2#64))) =
      true := by
  rw [show BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b + 2#64)) =
    BitVec.zeroExtend 64 b + 2#64 by bv_decide, bne_iff_ne]
  intro eq
  have := congrArg BitVec.toNat eq
  rw [X86.Counts.value (by omega)] at this
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat] at this
  omega

/-- The test for the opcode zero. -/
theorem zeroTest (a : BitVec 8) : (BitVec.zeroExtend 64 a == 0#64) = (a == 0#8) := by
  bv_decide

/-- The test for the opcodes one to sixteen. -/
theorem rangeTest (a : BitVec 8) : decide (15 < (BitVec.signExtend 64
    (BitVec.truncate 32 (BitVec.zeroExtend 64 a + 18446744073709551535#64)) &&& 255#64).toNat) =
      decide (15 < (a + 175#8).toNat) := by
  revert a
  decide +kernel

/-- The tests on an inline script. -/
theorem programInline (linked : Linked p m) (len : r 14 = word n) (obj : r 10 = data)
    (same : r 15 = data) (small : n ≤ 28) (read : Span p.readable data n)
    {a b : BitVec 8} (first : readLE m data 1 = a.zeroExtend 64)
    (second : readLE m (data + 1#64) 1 = b.zeroExtend 64) (miss : Misses n a b) :
    CheckedArrives p ⟨programEntry + 42, r, m⟩ fun t =>
      t.pc = programEntry + 104 ∧ (∀ j ∈ programQuiet, t.regs j = r j) ∧ t.regs 10 = 0 ∧
      t.mem = m := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  by_cases tiny : n ≤ 3
  · rv_steps 1 linked ex linked [len, X86.Counts.value (show n < 2 ^ 64 by omega), tiny,
      decide_true, ↓reduceIte]
    rv_steps 1 linked ex linked [] 104
    exact ⟨_, .refl, rfl, by simp [programQuiet, programRest, put_apply], rfl, rfl⟩
  · have r0 : DataAccess p.readable data 1 :=
      ⟨Nat.mod_one _, by simpa using read.field 0 1 (by simp; omega)⟩
    have r1 : DataAccess p.readable (data + 1#64) 1 :=
      ⟨Nat.mod_one _, read.field 1 1 (by omega)⟩
    rv_steps 1 linked ex linked [len, X86.Counts.value (show n < 2 ^ 64 by omega), tiny,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex linked [obj, first, zeroTest]
    by_cases zero : a = 0
    · have other := otherSize (b := b) (n := n) (by omega) (by
        rcases miss with h | h | h | h
        · omega
        · omega
        · exact absurd zero h.1
        · exact h)
      have test : (a == 0#8) = true := beq_iff_eq.mpr zero
      simp only [test, ↓reduceIte]
      rv_steps 1 linked ex linked [obj, second, len, shifts (n := n) (by omega)]
      simp only [other, ↓reduceIte]
      rv_steps 1 linked ex linked [] 104
      exact ⟨_, .refl, rfl, by simp [programQuiet, programRest, put_apply], rfl, rfl⟩
    · have test : (a == 0#8) = false := beq_eq_false_iff_ne.mpr zero
      simp only [test, Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 linked ex linked [rangeTest]
      by_cases range : 15 < (a + 175#8).toNat
      · simp only [range, decide_true, ↓reduceIte]
        exact ⟨_, .refl, rfl, by simp [programQuiet, programRest, put_apply], rfl, rfl⟩
      · have other := otherSize (b := b) (n := n) (by omega) (by
          rcases miss with h | h | h | h
          · omega
          · omega
          · exact absurd (shifted a ▸ h.2) range
          · exact h)
        simp only [range, decide_false, Bool.false_eq_true, ↓reduceIte]
        rv_steps 1 linked ex linked [same, second, len, shifts (n := n) (by omega)]
        simp only [other, ↓reduceIte]
        exact ⟨_, .refl, rfl, by simp [programQuiet, programRest, put_apply], rfl, rfl⟩

/-- The length test of the other storage form. -/
theorem farTest (small : n < 2 ^ 30) : decide ((BitVec.signExtend 64 (BitVec.truncate 32
    (word (n + 29) + 18446744073709551583#64))).toNat ≤ 38) = decide (4 ≤ n ∧ n ≤ 42) := by
  by_cases tiny : n < 4
  · interval_cases n <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have shift : word (k + 4 + 29) + 18446744073709551583#64 = word k := by
      rw [show k + 4 + 29 = k + 33 by omega, ← X86.Counts.add, BitVec.add_assoc]
      exact BitVec.add_zero _
    rw [shift, X86.Counts.signed (by omega), X86.Counts.value (by omega), decide_eq_decide]
    omega

/-- The tests on a script behind a pointer. -/
theorem programFar (linked : Linked p m) (len : r 14 = word (n + 29)) (obj : r 10 = script)
    (ptr : readLE m script 8 = data) (own : DataAccess p.readable script 8) (small : n < 2 ^ 30)
    (read : Span p.readable data n)
    {a b : BitVec 8} (first : readLE m data 1 = a.zeroExtend 64)
    (second : readLE m (data + 1#64) 1 = b.zeroExtend 64) (miss : Misses n a b) :
    CheckedArrives p ⟨programEntry + 90, r, m⟩ fun t =>
      t.pc = programEntry + 104 ∧ (∀ j ∈ programQuiet, t.regs j = r j) ∧ t.regs 10 = 0 ∧
      t.mem = m := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  rv_steps 1 linked ex linked [len, farTest small]
  by_cases range : 4 ≤ n ∧ n ≤ 42
  · simp only [range, and_self, decide_true, ↓reduceIte]
    have r0 : DataAccess p.readable data 1 :=
      ⟨Nat.mod_one _, by simpa using read.field 0 1 (by simp; omega)⟩
    have r1 : DataAccess p.readable (data + 1#64) 1 :=
      ⟨Nat.mod_one _, read.field 1 1 (by omega)⟩
    rv_steps 1 linked ex linked [obj, ptr, first, zeroTest]
    by_cases zero : a = 0
    · have other := otherSize (b := b) (n := n) (by omega) (by
        rcases miss with h | h | h | h
        · omega
        · omega
        · exact absurd zero h.1
        · exact h)
      have test : (a == 0#8) = true := beq_iff_eq.mpr zero
      simp only [test, ↓reduceIte]
      rv_steps 1 linked ex linked [second, len, X86.Counts.unbias,
        X86.Counts.signed (n := n) (by omega), shifts (n := n) (by omega)]
      simp only [other, ↓reduceIte]
      rv_steps 1 linked ex linked [] 104
      exact ⟨_, .refl, rfl, by simp [programQuiet, programRest, put_apply], rfl, rfl⟩
    · have test : (a == 0#8) = false := beq_eq_false_iff_ne.mpr zero
      simp only [test, Bool.false_eq_true, ↓reduceIte]
      rv_steps 1 linked ex linked [rangeTest]
      by_cases range : 15 < (a + 175#8).toNat
      · simp only [range, decide_true, ↓reduceIte]
        exact ⟨_, .refl, rfl, by simp [programQuiet, programRest, put_apply], rfl, rfl⟩
      · have other := otherSize (b := b) (n := n) (by omega) (by
          rcases miss with h | h | h | h
          · omega
          · omega
          · exact absurd (shifted a ▸ h.2) range
          · exact h)
        simp only [range, decide_false, Bool.false_eq_true, ↓reduceIte]
        rv_steps 1 linked ex linked [second, len, X86.Counts.unbias,
          X86.Counts.signed (n := n) (by omega), shifts (n := n) (by omega)]
        simp only [bne_comm.trans other, ↓reduceIte]
        exact ⟨_, .refl, rfl, by simp [programQuiet, programRest, put_apply], rfl, rfl⟩
  · simp only [range, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex linked [] 104
    exact ⟨_, .refl, rfl, by simp [programQuiet, programRest, put_apply], rfl, rfl⟩

/-- The epilogue. -/
theorem programLeave (linked : Linked p m) (room : Room p 0 96 0 sp)
    (top : r 2 = sp) (at_ : r 8 = cell)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 0) (0 + 96) cell guard)
    (cells : Cells m sp (programSaved guard back g)) (even : back.toNat % 2 = 0)
    (rest : ∀ j ∈ programOwn, r j = g j) :
    CheckedArrives p ⟨programEntry + 104, r, m⟩ fun t =>
      CallSite (sp + 96#64) g back t ∧ t.regs 10 = r 10 ∧ t.mem = m := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  have s2 := seen.read
  simp only [Cells, programSaved, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true] at cells
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := cells
  rv_steps 1 linked ex room [top, at_, c0, seen.value, bne, BitVec.xor_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 linked ex room [top, c1, c2, c3, c4, c5, c6, c7]
  simp only [programOwn, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at rest
  exact ⟨_, .refl, ⟨even_link even, rfl, by simp [saved, put_apply, rest]⟩, rfl, rfl⟩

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

/-- The function returns false exactly as the reference does. -/
theorem programFalse (linked : Linked p m) (room : Room p 0 96 0 sp)
    (top : r 2 = sp + 96#64) (link : r 1 = back) (even : back.toNat % 2 = 0)
    (obj : r 10 = script)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 0) (0 + 96) cell guard)
    (own : ScriptAt p m script data code) (apart : Apart (sp, 96) (script, 32))
    (clear : Apart (sp, 96) (data, code.length)) (none : Script.witnessProgram? code = none) :
    CheckedArrives p ⟨programEntry, r, m⟩ fun t => CallSite (sp + 96#64) r back t ∧
      t.regs 10 = 0 ∧ Changes [(sp, 96)] m t.mem := by
  have small := own.small
  have low : sp - BitVec.ofNat 64 0 = sp := BitVec.sub_zero _
  have finish {u w : State} (path : CheckedTrace p ⟨programEntry, r, m⟩ u)
      (path' : CheckedTrace p u w) (topU : u.regs 2 = sp) (cellU : u.regs 8 = cell)
      (restU : ∀ j ∈ programRest, u.regs j = r j) (keep : Changes [(sp, 96)] m u.mem)
      (cells : Cells u.mem sp (programSaved guard back r)) (pcW : w.pc = programEntry + 104)
      (quiet : ∀ j ∈ programQuiet, w.regs j = u.regs j) (zero : w.regs 10 = 0)
      (same : w.mem = u.mem) :
      CheckedArrives p ⟨programEntry, r, m⟩ fun t => CallSite (sp + 96#64) r back t ∧
        t.regs 10 = 0 ∧ Changes [(sp, 96)] m t.mem := by
    have seen' : GuardSeen p u.mem (sp - BitVec.ofNat 64 0) (0 + 96) cell guard :=
      seen.step keep (List.forall_mem_singleton.mpr (by rw [low]; exact .refl)) .refl
    have linked' := linked.trace path
    obtain ⟨pcW', rW, mW⟩ := w
    dsimp only at pcW quiet zero same
    subst pcW same
    obtain ⟨x, path3, site, value, same3⟩ := programLeave linked' room
      ((quiet 2 (by simp [programQuiet])).trans topU)
      ((quiet 8 (by simp [programQuiet])).trans cellU) seen' cells even fun j mem' => by
        have mem : j ∈ programRest := by
          simp only [programOwn, programRest, List.mem_cons] at mem' ⊢
          tauto
        exact (quiet j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))).trans (restU j mem)
    exact ⟨x, (path.trans path').trans path3, site, value.trans zero, same3 ▸ keep⟩
  rcases own.object with ⟨size, inline, eq⟩ | ⟨size, ptr⟩
  · obtain ⟨⟨pc', r1, m1⟩, path, pc, top', len, obj', same, at_, -, -, rest, keep, cells⟩ :=
      programEnter linked room top obj link seen own apart size (by omega)
    dsimp only at pc top' len obj' same at_ rest keep cells
    rw [ite_eq_right (by omega)] at pc
    subst pc
    replace keep := frameSlots (n := 96)
      (spots_cover (qs := [(0#64, 96)]) keep (by decide)) (by decide)
    have now := own.frame keep apart clear
    obtain ⟨w, path', pcW, quiet, zero, sameW⟩ := programInline (linked.trace path) len
      (obj'.trans eq) (same.trans eq) inline now.read (Btcd.RiscV.readByte ..)
      (Btcd.RiscV.readByte ..) (why none now)
    exact finish path path' top' at_ rest keep cells pcW quiet zero sameW
  · obtain ⟨⟨pc', r1, m1⟩, path, pc, top', len, obj', same, at_, -, -, rest, keep, cells⟩ :=
      programEnter linked room top obj link seen own apart size (by omega)
    dsimp only at pc top' len obj' same at_ rest keep cells
    rw [ite_eq_left (by omega)] at pc
    subst pc
    replace keep := frameSlots (n := 96)
      (spots_cover (qs := [(0#64, 96)]) keep (by decide)) (by decide)
    have now := own.frame keep apart clear
    have ptr' := (frameKeeps keep (apart.mono_right (.head (k := 8) (by decide)))).trans ptr
    obtain ⟨w, path', pcW, quiet, zero, sameW⟩ := programFar (linked.trace path) len obj' ptr'
      (first_access own.objectRead own.even 8 (by decide) (by decide)) (by omega) now.read
      (Btcd.RiscV.readByte ..) (Btcd.RiscV.readByte ..) (why none now)
    exact finish path path' top' at_ rest keep cells pcW quiet zero sameW

end BtcLean.Impl.ISA.RV64.CoreScriptHash
