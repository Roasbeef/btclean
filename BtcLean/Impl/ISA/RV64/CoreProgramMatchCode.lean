import BtcLean.Impl.ISA.ByteCopy
import BtcLean.Impl.ISA.Core.WitnessParts
import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.CoreScriptHashProgram
import BtcLean.Impl.ISA.RV64.CoreScriptHashSite

/-!
  # The code of IsWitnessProgram for a match on RV64

  If the script is a witness program, the function stores its version, asks
  for a block, copies the program into it and hands the block to the vector
  of its caller.

  Checked claims:
  * Both storage forms of the script pass all tests, and the version is the
    one of the reference.
  * The program is copied byte by byte.
  * The vector holds the block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put_apply)
open BtcLean.Impl.ISA.Core (shifted IsVersion opcodeVersion)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp cell script data new vec dst : Word}
  {r g : Nat → Word} {n l i : Nat} {a b : BitVec 8}

/-- The size byte fits. -/
private theorem sameSize (small : n < 2 ^ 31) (eq : b.toNat + 2 = n) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b + 2#64)) = word n := by
  have value : BitVec.zeroExtend 64 b + 2#64 = word n := by
    apply BitVec.eq_of_toNat_eq
    rw [X86.Counts.value (by omega)]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    omega
  rw [value, X86.Counts.signed (by omega)]

/-- The version is computed without a borrow. -/
private theorem versionValue (some : a ≠ 0) (range : (a - 0x51).toNat ≤ 15) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 a +
      18446744073709551536#64)) = opcodeVersion a := by
  rw [opcodeVersion, ite_eq_right some]
  revert a
  decide +kernel

/-- The registers of the body. -/
def matchRegs (g : Nat → Word) (sp cell vec : Word) : List (Nat × Word) :=
  [(2, sp), (8, cell), (9, vec), (3, g 3), (4, g 4), (22, g 22), (23, g 23), (24, g 24),
    (25, g 25), (26, g 26), (27, g 27)]

/-- The first three one by one. -/
theorem matchRegs_all (h : Regs (matchRegs g sp cell vec) r) :
    r 2 = sp ∧ r 8 = cell ∧ r 9 = vec :=
  ⟨h (2, sp) (by simp [matchRegs]), h (8, cell) (by simp [matchRegs]),
    h (9, vec) (by simp [matchRegs])⟩

/-- Show that a step keeps the registers of the body. -/
local macro "match_kept" : tactic => `(tactic| simp [matchRegs, put_apply])

/-- All tests have been passed and the version is known. -/
def Matched (g : Nat → Word) (sp cell vec dst obj : Word) (m : Memory) (a : BitVec 8)
    (t : State) : Prop :=
  t.pc = programEntry + 194 ∧ Regs (matchRegs g sp cell vec) t.regs ∧
    t.regs 13 = opcodeVersion a ∧ t.regs 11 = dst ∧ t.regs 15 = obj ∧ t.mem = m

/-- The tests on an inline script. -/
theorem matchInline (linked : Linked p m) (hold : Regs (matchRegs g sp cell vec) r)
    (len : r 14 = word n) (obj : r 10 = data) (same : r 15 = data) (into : r 11 = dst)
    (large : 4 ≤ n) (small : n ≤ 28) (read : Span p.readable data n)
    (first : readLE m data 1 = a.zeroExtend 64)
    (second : readLE m (data + 1#64) 1 = b.zeroExtend 64) (version : IsVersion a)
    (size : b.toNat + 2 = n) :
    CheckedArrives p ⟨programEntry + 42, r, m⟩ (Matched g sp cell vec dst data m a) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  have r0 : DataAccess p.readable data 1 :=
    ⟨Nat.mod_one _, by simpa using read.field 0 1 (by simp; omega)⟩
  have r1 : DataAccess p.readable (data + 1#64) 1 := ⟨Nat.mod_one _, read.field 1 1 (by omega)⟩
  have fits := sameSize (n := n) (by omega) size
  rv_steps 1 linked ex linked [len, X86.Counts.value (show n < 2 ^ 64 by omega),
    show ¬ n ≤ 3 by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 linked ex linked [obj, first, zeroTest]
  by_cases zero : a = 0
  · have test : (a == 0#8) = true := beq_iff_eq.mpr zero
    simp only [test, ↓reduceIte]
    rv_steps 1 linked ex linked [obj, second, len, fits, shifts (n := n) (by omega), bne,
      beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex linked [] 194
    exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by match_kept),
      by rw [opcodeVersion, ite_eq_left zero]; rfl, into, same, rfl⟩
  · have test : (a == 0#8) = false := beq_eq_false_iff_ne.mpr zero
    have range := version.resolve_left zero
    have value := versionValue zero range
    rw [shifted] at range
    simp only [test, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex linked [rangeTest, Nat.not_lt.mpr range, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex linked [same, second, len, fits, shifts (n := n) (by omega), bne,
      beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex linked [] 194
    exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by match_kept), value, into, same, rfl⟩

/-- The tests on a script behind a pointer. -/
theorem matchFar (linked : Linked p m) (hold : Regs (matchRegs g sp cell vec) r)
    (len : r 14 = word (n + 29)) (obj : r 10 = script) (same : r 15 = script)
    (into : r 11 = dst) (ptr : readLE m script 8 = data) (own : DataAccess p.readable script 8)
    (large : 4 ≤ n) (small : n ≤ 42) (read : Span p.readable data n)
    (first : readLE m data 1 = a.zeroExtend 64)
    (second : readLE m (data + 1#64) 1 = b.zeroExtend 64) (version : IsVersion a)
    (size : b.toNat + 2 = n) :
    CheckedArrives p ⟨programEntry + 90, r, m⟩ (Matched g sp cell vec dst script m a) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  have r0 : DataAccess p.readable data 1 :=
    ⟨Nat.mod_one _, by simpa using read.field 0 1 (by simp; omega)⟩
  have r1 : DataAccess p.readable (data + 1#64) 1 := ⟨Nat.mod_one _, read.field 1 1 (by omega)⟩
  have fits := sameSize (n := n) (by omega) size
  rv_steps 1 linked ex linked [len, farTest (show n < 2 ^ 30 by omega),
    show 4 ≤ n ∧ n ≤ 42 from ⟨large, small⟩, and_self, decide_true, ↓reduceIte]
  rv_steps 1 linked ex linked [obj, ptr, first, zeroTest]
  by_cases zero : a = 0
  · have test : (a == 0#8) = true := beq_iff_eq.mpr zero
    simp only [test, ↓reduceIte]
    rv_steps 1 linked ex linked [second, len, X86.Counts.unbias, fits,
      X86.Counts.signed (n := n) (by omega), shifts (n := n) (by omega), bne,
      beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex linked []
    rv_steps 1 linked ex linked [] 194
    exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by match_kept),
      by rw [opcodeVersion, ite_eq_left zero]; rfl, into, same, rfl⟩
  · have test : (a == 0#8) = false := beq_eq_false_iff_ne.mpr zero
    have range := version.resolve_left zero
    have value := versionValue zero range
    rw [shifted] at range
    simp only [test, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex linked [rangeTest, Nat.not_lt.mpr range, decide_false,
      Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex linked [second, len, X86.Counts.unbias, fits,
      X86.Counts.signed (n := n) (by omega), shifts (n := n) (by omega), bne,
      beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex linked [] 194
    exact ⟨_, .refl, by dsimp only; decide, keepRegs hold (by match_kept), value, into, same, rfl⟩

/-- The version is stored. -/
theorem matchVersion (linked : Linked p m) (into : r 11 = dst)
    (own : DataAccess p.writable dst 4) :
    CheckedArrives p ⟨programEntry + 194, r, m⟩ fun t => t.pc = programEntry + 196 ∧
      t.regs = r ∧ t.mem = storeLE 4 m dst (r 13) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  rv_steps 1 linked ex linked [into] 196
  exact ⟨_, .refl, by dsimp only, rfl, rfl⟩

/-- The registers once the bounds of the program are known. -/
def boundRegs (g : Nat → Word) (sp cell vec data : Word) (l : Nat) : List (Nat × Word) :=
  matchRegs g sp cell vec ++ [(18, data + 2#64), (21, data + word (l + 2))]

/-- The bounds of an inline script. -/
theorem matchBounds (linked : Linked p m) (hold : Regs (matchRegs g sp cell vec) r)
    (obj : r 15 = data) (small : l + 2 ≤ 28) (read : DataAccess p.readable (data + 28#64) 4)
    (size : readLE m (data + 28#64) 4 = word (l + 2)) :
    CheckedArrives p ⟨programEntry + 196, r, m⟩ fun t => t.pc = programEntry + 216 ∧
      Regs (boundRegs g sp cell vec data l) t.regs ∧ t.mem = m := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  rv_steps 1 linked ex linked [obj, size, X86.Counts.signed (show l + 2 < 2 ^ 31 by omega),
    X86.Counts.value (show l + 2 < 2 ^ 64 by omega), Nat.not_lt.mpr small, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 linked ex linked [obj, shifts (show l + 2 < 2 ^ 32 by omega)] 216
  exact ⟨_, .refl, by dsimp only, joinRegs (keepRegs hold (by match_kept))
    (by simp [Regs, put_apply]), rfl⟩

/-- The bounds of a script behind a pointer. -/
theorem matchBoundsFar (linked : Linked p m) (hold : Regs (matchRegs g sp cell vec) r)
    (obj : r 15 = script) (small : l ≤ 40) (own : DataAccess p.readable script 8)
    (ptr : readLE m script 8 = data) (read : DataAccess p.readable (script + 28#64) 4)
    (size : readLE m (script + 28#64) 4 = word (l + 2 + 29)) :
    CheckedArrives p ⟨programEntry + 196, r, m⟩ fun t => t.pc = programEntry + 216 ∧
      Regs (boundRegs g sp cell vec data l) t.regs ∧ t.mem = m := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  rv_steps 1 linked ex linked [obj, size, X86.Counts.signed (show l + 2 + 29 < 2 ^ 31 by omega),
    X86.Counts.value (show l + 2 + 29 < 2 ^ 64 by omega), show 28 < l + 2 + 29 by omega,
    decide_true, ↓reduceIte]
  rv_steps 1 linked ex linked [obj, ptr, X86.Counts.unbias,
    X86.Counts.signed (show l + 2 < 2 ^ 31 by omega)]
  exact ⟨_, .refl, by dsimp only, joinRegs (keepRegs hold (by match_kept))
    (by simp [Regs, put_apply]), rfl⟩

/-- The registers around the request of the block. -/
def askRegs (g : Nat → Word) (sp cell vec data : Word) (l : Nat) : List (Nat × Word) :=
  boundRegs g sp cell vec data l ++ [(19, word l), (20, word l)]

/-- The block for the program is requested. -/
theorem matchAsk (linked : Linked p m) (room : Room p 4096 96 0 sp)
    (hold : Regs (boundRegs g sp cell vec data l) r) (pos : 0 < l) (small : l ≤ 40) :
    CheckedArrives p ⟨programEntry + 216, r, m⟩ fun t =>
      t.pc = (HeapService.new).base ∧ t.regs 1 = programEntry + 248 ∧ t.regs 10 = word l ∧
      Regs (askRegs g sp cell vec data l) t.regs ∧ Changes (spots sp [(0#64, 24)]) m t.mem := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  obtain ⟨r2, r8, r9⟩ := matchRegs_all (headRegs hold)
  have r18 : r 18 = data + 2#64 := hold (18, _) (by simp [boundRegs])
  have r21 : r 21 = data + word (l + 2) := hold (21, _) (by simp [boundRegs])
  have size : data + (word (l + 2) + -(data + 2#64)) = word l := by
    rw [show word (l + 2) = word l + 2#64 from (X86.Counts.add l 2).symm]
    grind
  have signed := X86.Counts.signed (show l < 2 ^ 31 by omega)
  have none : (word l == 0#64) = false := by
    have := X86.Counts.same (n := l) (k := 0) (by omega) (by decide)
    rwa [decide_eq_false (by omega)] at this
  have positive : ¬ (word l).toInt < (0#64).toInt := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [X86.Counts.value (by omega)]; omega)]
    exact Int.not_lt.mpr (Int.natCast_nonneg _)
  rv_steps 4 linked ex room [r2, r18, r21, size, signed, positive, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  rv_steps 2 linked ex room [none, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, .refl, by dsimp only [HeapService.base]; decide, rfl, rfl,
    joinRegs (keepRegs hold (by simp [boundRegs, matchRegs, put_apply]))
      (by simp [Regs, put_apply]), by rv_spots⟩

/-- The registers of the copy loop. -/
def copyRegs (g : Nat → Word) (sp cell vec new : Word) (l : Nat) : List (Nat × Word) :=
  matchRegs g sp cell vec ++ [(12, new + word l), (16, new), (20, new + word l)]

/-- The block is there. -/
theorem matchGranted (linked : Linked p m) (hold : Regs (askRegs g sp cell vec data l) r)
    (at_ : r 10 = new) (pos : 0 < l) (small : l ≤ 40) :
    CheckedArrives p ⟨programEntry + 248, r, m⟩ fun t => t.pc = programEntry + 264 ∧
      Regs (copyRegs g sp cell vec new l) t.regs ∧ t.regs 14 = data + 2#64 ∧ t.regs 15 = new ∧
      t.mem = m := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  have r18 : r 18 = data + 2#64 := hold (18, _) (by simp [askRegs, boundRegs])
  have r21 : r 21 = data + word (l + 2) := hold (21, _) (by simp [askRegs, boundRegs])
  have r19 : r 19 = word l := hold (19, word l) (by simp [askRegs])
  have r20 : r 20 = word l := hold (20, word l) (by simp [askRegs])
  have differ : (data + word (l + 2) == data + 2#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have := congrArg BitVec.toNat (add_left_cancel eq)
    rw [X86.Counts.value (by omega)] at this
    simp at this
    omega
  rv_steps 1 linked ex linked [at_, r18, r19, r20, r21, differ, Bool.false_eq_true, ↓reduceIte]
  rv_steps 1 linked ex linked [r18, r19] 264
  exact ⟨_, .refl, by dsimp only, joinRegs (keepRegs (headRegs (headRegs hold)) (by match_kept))
    (by simp [Regs, put_apply, BitVec.add_comm]), rfl, rfl, rfl⟩

/-- One byte is copied. -/
theorem matchByte (linked : Linked p m) (hold : Regs (copyRegs g sp cell vec new l) r)
    (from_ : r 14 = data + word i) (into : r 15 = new + word i) (small : l ≤ 40) (lt : i < l)
    (read : Span p.readable (data + word i) 1) (write : Span p.writable (new + word i) 1) :
    CheckedArrives p ⟨programEntry + 264, r, m⟩ fun t =>
      t.pc = (if i + 1 = l then programEntry + 280 else programEntry + 264) ∧
      Regs (copyRegs g sp cell vec new l) t.regs ∧ t.regs 14 = data + word (i + 1) ∧
      t.regs 15 = new + word (i + 1) ∧
      t.mem = storeLE 1 m (new + word i) (readLE m (data + word i) 1) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  have r12 : r 12 = new + word l := hold (12, _) (by simp [copyRegs])
  have r0 : DataAccess p.readable (data + word i) 1 := ⟨Nat.mod_one _, read⟩
  have w0 : DataAccess p.writable (new + word i) 1 := ⟨Nat.mod_one _, write⟩
  have next (q : Word) : q + word i + 1#64 = q + word (i + 1) := by
    rw [BitVec.add_assoc, show (1#64 : Word) = word 1 from rfl, X86.Counts.add]
  have back : new + word (i + 1) + 18446744073709551615#64 = new + word i := by
    rw [← next, BitVec.add_assoc, show (1#64 : Word) + 18446744073709551615#64 = 0 by decide]
    exact BitVec.add_zero _
  have test : (new + word l == new + word (i + 1)) = decide (l = i + 1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro eq
      have := congrArg BitVec.toNat (add_left_cancel eq)
      rwa [X86.Counts.value (by omega), X86.Counts.value (by omega)] at this
    · rintro rfl
      rfl
  rv_steps 1 linked ex linked [from_, into, next, back]
  rv_steps 1 linked ex linked [r12, next, bne, test]
  refine ⟨_, .refl, ?_, keepRegs hold (by simp [copyRegs, matchRegs, put_apply]), rfl, rfl, rfl⟩
  by_cases last : i + 1 = l
  · simp [last]
  · simp [last, Ne.symm last]

/-- The byte loaded into a register is stored unchanged. -/
private theorem byte_low (heap : Memory) (a : Word) :
    ((readLE heap a 1).truncate 8 : BitVec 8) = heap a := by
  rw [Btcd.RiscV.readByte]
  simp

/-- All bytes are copied. -/
theorem matchCopy (linked : Linked p m) (hold : Regs (copyRegs g sp cell vec new l) r)
    (from_ : r 14 = data) (into : r 15 = new) (pos : 0 < l) (small : l ≤ 40)
    (read : Span p.readable data l) (write : Span p.writable new l)
    (apart : DisjointRead new l data l) :
    CheckedArrives p ⟨programEntry + 264, r, m⟩ fun t => t.pc = programEntry + 280 ∧
      Regs (copyRegs g sp cell vec new l) t.regs ∧ ByteCopy m t.mem new data l l := by
  suffices ∀ i ≤ l, ∃ t, CheckedTrace p ⟨programEntry + 264, r, m⟩ t ∧
      t.pc = (if i = l then programEntry + 280 else programEntry + 264) ∧
      Regs (copyRegs g sp cell vec new l) t.regs ∧ ByteCopy m t.mem new data l i ∧
      t.regs 14 = data + word i ∧ t.regs 15 = new + word i by
    obtain ⟨t, path, pc, regs, copied, -⟩ := this l le_rfl
    rw [ite_eq_left rfl] at pc
    exact ⟨t, path, pc, regs, copied⟩
  intro i bound
  induction i with
  | zero =>
    refine ⟨_, .refl, ?_, hold, .start, by simpa [word] using from_, by simpa [word] using into⟩
    rw [ite_eq_right (by omega)]
  | succ i ih =>
    obtain ⟨⟨c, g', heap⟩, path, pc, regs, copied, g14, g15⟩ := ih (by omega)
    rw [ite_eq_right (by omega)] at pc
    dsimp only at *
    subst pc
    have own : ∀ r ∈ [(new, l)], Span p.writable r.1 r.2 := List.forall_mem_singleton.mpr write
    obtain ⟨t, step, pc', regs', t14, t15, mem⟩ := matchByte
      (linked.changes copied.changes own) regs g14 g15 small (by omega)
      (read.field i 1 (by omega)) (write.field i 1 (by omega))
    refine ⟨t, path.trans step, pc', regs', ?_, t14, t15⟩
    rw [mem]
    exact copied.step (by omega) (by omega) apart _ (byte_low ..)

/-- The memory once the vector holds the block. -/
def headerMemory (m : Memory) (vec new : Word) (l : Nat) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m vec new) (vec + 8#64) (new + word l)) (vec + 16#64)
    (new + word l)

/-- The empty vector takes the block. -/
theorem matchStore (linked : Linked p m) (hold : Regs (copyRegs g sp cell vec new l) r)
    (even : vec.toNat % 8 = 0) (read : Span p.readable vec 24) (write : Span p.writable vec 24)
    (empty : readLE m vec 8 = 0) :
    CheckedArrives p ⟨programEntry + 280, r, m⟩ fun t => t.pc = programEntry + 104 ∧
      t.regs 10 = 1 ∧ Regs (copyRegs g sp cell vec new l) t.regs ∧
      t.mem = headerMemory m vec new l := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [CoreEval.Code.base, CoreEval.Code.image] at linked ex
  have r9 := (matchRegs_all (headRegs hold)).2.2
  have r12 : r 12 = new + word l := hold (12, _) (by simp [copyRegs])
  have r16 : r 16 = new := hold (16, new) (by simp [copyRegs])
  have r20 : r 20 = new + word l := hold (20, _) (by simp [copyRegs])
  have l0 := first_access read even 8 (by decide) (by decide)
  have l16 := field_access read even 16#64 8 (by decide) (by decide)
  have s0 := first_access write even 8 (by decide) (by decide)
  have s8 := field_access write even 8#64 8 (by decide) (by decide)
  have s16 := field_access write even 16#64 8 (by decide) (by decide)
  rv_steps 4 linked ex linked [r9, r12, r16, r20, empty]
  rv_steps 1 linked ex linked [] 104
  exact ⟨_, .refl, by dsimp only; decide, rfl,
    keepRegs hold (by simp [copyRegs, matchRegs, put_apply]), rfl⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
