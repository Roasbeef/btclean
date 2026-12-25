import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.X86.AlignedLoad
import BtcLean.Impl.ISA.X86.PieceTactic
import BtcLean.Impl.ISA.X86.ScriptHashProgram

/-!
  # The code of IsWitnessProgram for a match on x86-64

  If the script is a witness program, the function stores its version, asks
  for a block, copies the program into it and hands the block to the vector
  of its caller.

  Checked claims:
  * Both storage forms of the script pass all tests, and the version is the
    one of the reference.
  * The program is copied byte by byte.
  * The vector holds the block.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core (shifted)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp script data new vec dst : Word} {r : Nat → Word}
  {f : Flags} {n l i : Nat} {a b : BitVec 8}

/-- The first byte is a version opcode. -/
def IsVersion (a : BitVec 8) : Prop := a = 0 ∨ (a - 0x51).toNat ≤ 15

/-- The witness version of an opcode. -/
def opcodeVersion (a : BitVec 8) : Word := if a = 0 then 0 else a.zeroExtend 64 - 80#64

/-- The size byte fits. -/
private theorem sameSize (small : n < 2 ^ 32) (eq : b.toNat + 2 = n) :
    (BitVec.zeroExtend 64 b + 2#64 == word n) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [Counts.value (by omega)]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

/-- The version is computed without a borrow. -/
private theorem versionValue (some : a ≠ 0) (range : (a - 0x51).toNat ≤ 15) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 a - 80)) = opcodeVersion a := by
  rw [opcodeVersion, ite_eq_right some]
  revert a
  decide +kernel

/-- The registers after the tests. -/
def Matched (fs : Word) (r : Nat → Word) (m : Memory) (a : BitVec 8) (t : State) : Prop :=
  t.pc = programEntry + 207 ∧ t.fsBase = fs ∧ t.regs 7 = opcodeVersion a ∧
    (∀ j ∈ [0, 4, 5, 6, 15], t.regs j = r j) ∧ t.mem = m

/-- The tests on an inline script. -/
theorem matchInline (linked : Linked p m) (len : r 2 = word n) (obj : r 7 = data)
    (same : r 0 = data) (large : 4 ≤ n) (small : n ≤ 28) (read : UserSpan p.readable data n)
    (first : readLE m data 1 = a.zeroExtend 64)
    (second : readLE m (data + 1#64) 1 = b.zeroExtend 64) (version : IsVersion a)
    (size : b.toNat + 2 = n) :
    CheckedArrives p ⟨programEntry + 46, r, f, m, fs⟩ (Matched fs r m a) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  have low := Counts.low (n := n) (by omega)
  have low3 : BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) = 3#64 := by decide
  have test := decide_eq_false (show ¬ n ≤ 3 by omega)
  have r0 : UserSpan p.readable data 1 := read.head 1 (by omega)
  have r1 : UserSpan p.readable (data + 1#64) 1 := read.field 1 1 (by omega)
  have fits := sameSize (n := n) (by omega) size
  x86_steps 2 linked ex linked [len, obj, same, first, second, low, low3,
    Counts.value (show n < 2 ^ 64 by omega),
    Counts.upTo (n := n) (k := 3) (by omega) (by decide), test, Bool.false_eq_true, ↓reduceIte]
  by_cases zero : a = 0
  · subst zero
    rw [zeroTest]
    simp only [beq_self_eq_true, ↓reduceIte]
    x86_steps 1 linked ex linked [len, same, second, fits, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] 106
    x86_steps 1 linked ex linked [] 207
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
      by simp [put_apply], rfl⟩
  · have test : (a == 0) = false := beq_eq_false_iff_ne.mpr zero
    have range := version.resolve_left zero
    have value := versionValue zero range
    rw [shifted] at range
    simp only [zeroTest, test, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex linked [rangeTest] 106
    simp only [range, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex linked [len, same, second, fits, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] 106
    x86_steps 1 linked ex linked [] 207
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ?_,
      by simp [put_apply], rfl⟩
    exact value

/-- The tests on a script behind a pointer. -/
theorem matchFar (linked : Linked p m) (len : r 2 = word (n + 29)) (obj : r 7 = script)
    (ptr : readLE m script 8 = data) (own : UserSpan p.readable script 8) (large : 4 ≤ n)
    (small : n ≤ 42) (read : UserSpan p.readable data n)
    (first : readLE m data 1 = a.zeroExtend 64)
    (second : readLE m (data + 1#64) 1 = b.zeroExtend 64) (version : IsVersion a)
    (size : b.toNat + 2 = n) :
    CheckedArrives p ⟨programEntry + 96, r, f, m, fs⟩ (Matched fs r m a) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  have r0 : UserSpan p.readable data 1 := read.head 1 (by omega)
  have r1 : UserSpan p.readable (data + 1#64) 1 := read.field 1 1 (by omega)
  have fits := sameSize (n := n) (by omega) size
  have test : (4 ≤ n ∧ n ≤ 42) = True := eq_true ⟨large, small⟩
  x86_steps 1 linked ex linked [len, farTest (show n < 2 ^ 31 by omega), test, decide_true,
    ↓reduceIte]
  x86_steps 1 linked ex linked [obj, ptr, first, second]
  by_cases zero : a = 0
  · subst zero
    rw [zeroTest]
    simp only [beq_self_eq_true, ↓reduceIte]
    x86_steps 1 linked ex linked [len, second, farSize (show n < 2 ^ 31 by omega), fits,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] 106
    x86_steps 1 linked ex linked [] 205
    x86_steps 1 linked ex linked [] 207
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
      by simp [put_apply], rfl⟩
  · have test : (a == 0) = false := beq_eq_false_iff_ne.mpr zero
    have range := version.resolve_left zero
    have value := versionValue zero range
    rw [shifted] at range
    simp only [zeroTest, test, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex linked [rangeTest] 106
    simp only [range, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex linked [len, second, farSize (show n < 2 ^ 31 by omega), fits,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] 106
    x86_steps 1 linked ex linked [] 89
    x86_steps 1 linked ex linked [] 207
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ?_,
      by simp [put_apply], rfl⟩
    exact value

/-- The version is stored. -/
theorem matchVersion (linked : Linked p m) (into : r 6 = dst) (own : UserSpan p.writable dst 4) :
    CheckedArrives p ⟨programEntry + 207, r, f, m, fs⟩ (fun t => t.pc = programEntry + 209 ∧
      t.fsBase = fs ∧ t.regs = r ∧ t.mem = storeLE 4 m dst (r 7)) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  x86_block linked
  x86_norm [into]
  refine ⟨own, (store_next linked ex own fun linked => ?_).2⟩
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, rfl, rfl⟩

/-- The bounds of the script. -/
def Bounded (fs : Word) (r : Nat → Word) (m : Memory) (data : Word) (n : Nat) (t : State) : Prop :=
  t.pc = programEntry + 229 ∧ t.fsBase = fs ∧ t.regs 3 = data ∧ t.regs 12 = data + word n ∧
    (∀ j ∈ [4, 5, 15], t.regs j = r j) ∧ t.mem = m

/-- The bounds of an inline script. -/
theorem matchBounds (linked : Linked p m) (obj : r 0 = data) (small : n ≤ 28)
    (read : UserSpan p.readable (data + 28#64) 4)
    (size : readLE m (data + 28#64) 4 = word n) :
    CheckedArrives p ⟨programEntry + 209, r, f, m, fs⟩ (Bounded fs r m data n) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  have test : (!decide (n ≤ 28)) = false := by simp [small]
  x86_steps 1 linked ex linked [obj, size, Counts.low (n := n) (by omega), Counts.low28,
    Counts.value (show n < 2 ^ 64 by omega), Counts.inline (show n < 2 ^ 64 by omega), test,
    Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex linked [obj] 229
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
    BitVec.add_comm _ _, by simp [put_apply], rfl⟩

/-- The bounds of a script behind a pointer. -/
theorem matchBoundsFar (linked : Linked p m) (obj : r 0 = script) (small : n ≤ 42)
    (read : UserSpan p.readable script 32) (ptr : readLE m script 8 = data)
    (size : readLE m (script + 28#64) 4 = word (n + 29)) :
    CheckedArrives p ⟨programEntry + 209, r, f, m, fs⟩ (Bounded fs r m data n) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  have test : (!decide (n + 29 ≤ 28)) = true := by simp
  have low := read.head 8 (by decide)
  have high := read.field 28 4 (by decide)
  x86_steps 1 linked ex linked [obj, size, Counts.low (n := n + 29) (by omega), Counts.low28,
    Counts.value (show n + 29 < 2 ^ 64 by omega), Counts.inline (show n + 29 < 2 ^ 64 by omega),
    test, ↓reduceIte]
  x86_steps 1 linked ex linked [obj, ptr, farSize (show n < 2 ^ 31 by omega),
    Counts.signed (show n < 2 ^ 31 by omega)]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
    BitVec.add_comm _ _, by simp [put_apply], rfl⟩

/-- The block for the program is requested. -/
theorem matchAsk (linked : Linked p m) (room : StackRoom p 4104 80 0 sp)
    (top : r 4 = sp) (from_ : r 3 = data) (stop : r 12 = data + word (l + 2)) (pos : 0 < l)
    (small : l ≤ 40) :
    CheckedArrives p ⟨programEntry + 229, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs t.regs heap (HeapService.new).base (programEntry + 284) t ∧
      t.regs 7 = word l ∧ t.regs 13 = word l ∧ t.regs 14 = data + 2#64 ∧
      (∀ j ∈ [3, 5, 12, 15], t.regs j = r j) ∧
      Changes (spots sp [(0#64, 24)]) m heap) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  have size : data + word (l + 2) - (data + 2#64) = word l := by
    rw [show word (l + 2) = word l + 2#64 from (Counts.add l 2).symm]
    grind
  x86_steps 2 linked ex room [top, from_, stop, size]
  have low : ((word l).truncate 32).zeroExtend 64 = word l := Counts.low (by omega)
  have signed := Counts.signed (show l < 2 ^ 31 by omega)
  have none : (word l == 0#64) = false := by
    have := Counts.same (n := l) (k := 0) (by omega) (by decide)
    rwa [decide_eq_false (by omega)] at this
  have positive : ((word l).truncate 32).toInt = l := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp [word] <;> omega
  x86_steps 1 linked ex room [low, signed, positive]
  simp only [show ¬ ((l : Int) < 0) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  x86_steps 2 linked ex room [top, none, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, _,
    ⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq], by rw [linkSlot_eq]; rfl,
      fun _ _ => rfl⟩, rfl, rfl, rfl, by simp [put_apply], ?_⟩
  spot_changes

/-- The block is there. -/
theorem matchGranted (linked : Linked p m) (from_ : r 3 = data) (at_ : r 0 = new)
    (start : r 14 = data + 2#64) (stop : r 12 = data + word (l + 2)) (count : r 13 = word l)
    (pos : 0 < l) (small : l ≤ 40) :
    CheckedArrives p ⟨programEntry + 284, r, f, m, fs⟩ (fun t => t.pc = programEntry + 312 ∧
      t.fsBase = fs ∧ t.regs 1 = word l ∧ t.regs 2 = 0 ∧ t.regs 13 = new + word l ∧
      (∀ j ∈ [0, 3, 4, 5, 15], t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  have differ : (data + 2#64 == data + word (l + 2)) = false := by
    have := Counts.same (n := 2) (k := l + 2) (by omega) (by omega)
    rw [decide_eq_false (by omega), beq_eq_false_iff_ne] at this
    rw [beq_eq_false_iff_ne]
    exact fun eq => this (by simpa [word] using eq)
  have size : data + word (l + 2) + 18446744073709551614#64 - data = word l := by
    rw [show word (l + 2) = word l + 2#64 from (Counts.add l 2).symm]
    grind
  x86_steps 1 linked ex linked [from_, at_, start, stop, count, differ, Bool.false_eq_true,
    ↓reduceIte]
  x86_steps 1 linked ex linked [from_, at_, start, stop, count, size] 312
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, ?_, by simp [put_apply],
    ?_, by simp [put_apply, at_], rfl⟩ <;> dsimp only [put_apply, ↓reduceIte]
  · rw [← size, BitVec.sub_eq_add_neg]
    simp only [BitVec.add_assoc, ↓reduceIte]
  · exact BitVec.add_comm _ _

/-- One byte is copied. -/
theorem matchByte (linked : Linked p m) (from_ : r 3 = data) (into : r 0 = new)
    (at_ : r 2 = word i) (count : r 1 = word l) (small : l ≤ 40) (lt : i < l)
    (read : UserSpan p.readable (data + 2#64 + word i) 1)
    (write : UserSpan p.writable (new + word i) 1) :
    CheckedArrives p ⟨programEntry + 312, r, f, m, fs⟩ (fun t =>
      t.pc = (if i + 1 = l then programEntry + 330 else programEntry + 312) ∧ t.fsBase = fs ∧
      t.regs 2 = word (i + 1) ∧ (∀ j, j ≠ 2 → j ≠ 6 → t.regs j = r j) ∧
      t.mem = storeLE 1 m (new + word i) (readLE m (data + 2#64 + word i) 1)) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  rw [BitVec.add_assoc, BitVec.add_comm 2#64] at read
  x86_block linked
  x86_norm [from_, into, at_, count]
  refine ⟨read, write, (store_next linked ex write fun linked => ?_).2⟩
  x86_steps 1 linked ex linked [from_, into, at_, count]
  rw [show word i + 1#64 = word (i + 1) from Counts.add i 1]
  have test : (!word l == word (i + 1)) = !decide (i + 1 = l) := by
    rw [Counts.same (by omega) (by omega)]
    simp [eq_comm]
  by_cases last : i + 1 = l
  · simp only [test, decide_eq_true last, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [last, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only, rfl, last ▸ rfl,
      fun j zero one => by simp [put_apply, zero, one], by rw [BitVec.add_comm 2#64]⟩
  · simp only [test, last, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl,
      fun j zero one => by simp [put_apply, zero, one], by rw [BitVec.add_comm 2#64]⟩

/-- A byte of the block is stored. -/
private theorem store_part {v : Word} (lt : i < l) :
    Changes [(new, l)] m (storeLE 1 m (new + word i) v) :=
  storeLE_changes.parts fun _ mem => ⟨(new, l), List.mem_singleton_self _,
    List.mem_singleton.mp mem ▸ .at_ (s := (new, l)) (word i) 1 (by
      have := Nat.mod_le i (2 ^ 64)
      simp only [word, BitVec.toNat_ofNat]
      omega)⟩

/-- It has the new value. -/
private theorem store_at {v : Word} : storeLE 1 m (new + word i) v (new + word i) =
    v.truncate 8 := by
  simp [storeLE]

/-- Another byte keeps its value. -/
private theorem store_other {v : Word} {j : Nat} (ne : j ≠ i) (small : j < 2 ^ 64)
    (small' : i < 2 ^ 64) : storeLE 1 m (new + word i) v (new + word j) = m (new + word j) := by
  refine ite_eq_right ?_
  rw [Nat.lt_one_iff]
  intro zero
  have eq : new + word j = new + word i := sub_eq_zero.mp (BitVec.eq_of_toNat_eq zero)
  have := congrArg BitVec.toNat (add_left_cancel eq)
  rw [Counts.value small, Counts.value small'] at this
  exact ne this

/-- The bytes from `i` on are copied. -/
private theorem copyFrom (linked : Linked p m) (from_ : r 3 = data) (into : r 0 = new)
    (count : r 1 = word l) (small : l ≤ 40) (at_ : r 2 = word i) (lt : i < l)
    (read : UserSpan p.readable (data + 2#64) l) (write : UserSpan p.writable new l)
    (apart : Apart (new, l) (data + 2#64, l)) :
    CheckedArrives p ⟨programEntry + 312, r, f, m, fs⟩ (fun t => t.pc = programEntry + 330 ∧
      t.fsBase = fs ∧ (∀ j, j ≠ 2 → j ≠ 6 → t.regs j = r j) ∧ Changes [(new, l)] m t.mem ∧
      (∀ j < i, t.mem (new + word j) = m (new + word j)) ∧
      ∀ j < l, i ≤ j → t.mem (new + word j) = m (data + 2#64 + word j)) := by
  obtain ⟨n, more⟩ : ∃ n, l = i + 1 + n := ⟨l - (i + 1), by omega⟩
  induction n generalizing i r f m with
  | zero =>
    obtain ⟨user, t, path, pc, tls, two, regs, same⟩ := matchByte (f := f) (fs := fs) linked from_
      into at_ count small lt (read.field i 1 (by omega)) (write.field i 1 (by omega))
    rw [ite_eq_left (by omega)] at pc
    refine ⟨user, t, path, pc, tls, regs, same ▸ store_part lt, fun j less => ?_,
      fun j less le => ?_⟩
    · rw [same, store_other (by omega) (by omega) (by omega)]
    · obtain rfl : j = i := by omega
      rw [same, store_at, Btcd.RiscV.readByte]
      simp
  | succ n ih =>
    obtain ⟨user, t, path, pc, tls, two, regs, same⟩ := matchByte (f := f) (fs := fs) linked from_
      into at_ count small lt (read.field i 1 (by omega)) (write.field i 1 (by omega))
    rw [ite_eq_right (by omega)] at pc
    have linked := linked.trace path
    obtain ⟨pcT, r', f', m', fsT⟩ := t
    dsimp only at *
    subst pc tls
    obtain ⟨-, w, path', pcW, tlsW, regsW, keep, old, copied⟩ := ih (r := r') (f := f') linked
      ((regs 3 (by decide) (by decide)).trans from_) ((regs 0 (by decide) (by decide)).trans into)
      ((regs 1 (by decide) (by decide)).trans count) two (by omega) (by omega)
    have first : Changes [(new, l)] m m' := same ▸ store_part lt
    refine ⟨user, w, path.trans path', pcW, tlsW, fun j two six => (regsW j two six).trans
      (regs j two six), first.trans keep, fun j less => ?_, fun j less le => ?_⟩
    · rw [old j (by omega), same, store_other (by omega) (by omega) (by omega)]
    · rcases Nat.eq_or_lt_of_le le with rfl | more
      · rw [old _ (by omega), same, store_at, Btcd.RiscV.readByte]
        simp
      · rw [copied j less more]
        exact first _ (outside_iff.mpr (List.forall_mem_singleton.mpr fun hit =>
          apart _ hit (hits_offset less)))

/-- The program is copied into the block. -/
theorem matchCopy (linked : Linked p m) (from_ : r 3 = data) (into : r 0 = new)
    (count : r 1 = word l) (small : l ≤ 40) (at_ : r 2 = 0) (pos : 0 < l)
    (read : UserSpan p.readable (data + 2#64) l) (write : UserSpan p.writable new l)
    (apart : Apart (new, l) (data + 2#64, l)) :
    CheckedArrives p ⟨programEntry + 312, r, f, m, fs⟩ (fun t => t.pc = programEntry + 330 ∧
      t.fsBase = fs ∧ (∀ j, j ≠ 2 → j ≠ 6 → t.regs j = r j) ∧ Changes [(new, l)] m t.mem ∧
      ∀ j < l, t.mem (new + word j) = m (data + 2#64 + word j)) := by
  obtain ⟨user, t, path, pc, tls, regs, keep, -, copied⟩ := copyFrom (f := f) (fs := fs) (i := 0)
    linked from_ into count small at_ pos read write apart
  exact ⟨user, t, path, pc, tls, regs, keep, fun j less => copied j less (Nat.zero_le j)⟩

/-- The header of a vector with one block. -/
def headerMemory (m : Memory) (vec new : Word) (l : Nat) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m vec new) (vec + 8#64) (new + word l)) (vec + 16#64)
    (new + word l)

/-- The empty vector of the caller gets the block, and the result is true. -/
theorem matchStore (linked : Linked p m) (dst : r 5 = vec) (at_ : r 0 = new)
    (count : r 1 = word l) (stop : r 13 = new + word l) (own : UserSpan p.writable vec 24)
    (read : UserSpan p.readable vec 24) (none : readLE m vec 8 = 0) :
    CheckedArrives p ⟨programEntry + 330, r, f, m, fs⟩ (fun t => t.pc = programEntry + 106 ∧
      t.fsBase = fs ∧ t.regs 1 = 1 ∧ (∀ j ∈ [4, 15], t.regs j = r j) ∧
      t.mem = headerMemory m vec new l) := by
  have ex := (linked .witness).2
  replace linked := (linked .witness).1
  simp only [Interpreter.Code.base, Interpreter.Code.image] at linked ex
  have low := read.head 8 (by decide)
  have high := read.at_ 16#64 8 (by decide)
  x86_block linked
  x86_norm [dst, at_, count, stop, none]
  refine ⟨low, high, piece_first linked ex own (by decide) fun linked => ?_⟩
  x86_block linked
  x86_norm [dst]
  refine piece_next linked ex own 8#64 (by decide) fun linked => ?_
  x86_block linked
  x86_norm [dst, stop]
  refine piece_next linked ex own 16#64 (by decide) fun linked => ?_
  have empty : ((0#64 : Word) == 0#64) = true := by decide
  x86_steps 1 linked ex linked [empty, ↓reduceIte]
  x86_steps 1 linked ex linked [] 106
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, by simp [put_apply],
    by simp [put_apply], ?_⟩
  rw [headerMemory, BitVec.add_comm new]

end BtcLean.Impl.ISA.X86.ScriptHash
