import BtcLean.Impl.ISA.X86.LegacyHashScan

/-!
  # Copying the script code in x86-64 SignatureHash

  After the length the serializer reads the script a second time. The
  bytes between two separators are written with one call. One local keeps
  the start of the open piece.

  Checked claims:
  * Each block reaches the next call with the right cursor and end.
  * A piece ends just before the separator that closes it.
  * The last piece ends where GetScriptOp stopped.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages (coreAMD64GetOpBase)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open WitnessHash
open CoreSha (Service)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs script data ctx cur : Word} {m : Memory}
  {rs : List (Word × Nat)} {g : Nat → Word} {t : State} {code : List UInt8} {a b : Nat}

/-- The second pass starts at the first byte again. -/
theorem copyStart (h : Point sp fs m rs (copying g sp) 553#64 t) (env : Env p sp t.mem)
    (first : readLE t.mem (sp + 8#64) 8 = data) :
    CheckedArrives p t (fun u => u.pc = here + 617#64 ∧ u.regs 4 = sp ∧ u.fsBase = fs ∧
      (∀ j ∈ saved, u.regs j = copying g sp j) ∧
      u.mem = storeLE 8 t.mem (sp + 168#64) data) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  x86_steps 2 linked ex room [top, first] 617
  exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩, rfl⟩

/-- The loop head passes the cursor and the end of the script to
GetScriptOp. -/
theorem copyAsk (h : Point sp fs m rs (copying g sp) 617#64 t) (env : Env p sp t.mem)
    (obj : Script p sp t.mem script data code) (body : g 3 = script) :
    CheckedArrives p t (fun u =>
      Calling sp fs (copying g sp) t.mem coreAMD64GetOpBase (here + 592#64) u ∧
      u.regs 7 = sp + 168#64 ∧ u.regs 2 = sp + 156#64 ∧ u.regs 1 = 0 ∧
      u.regs 6 = data + word code.length) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  obtain ⟨a28, a0, form⟩ := script_reads obj
  have short := obj.small
  dsimp only at *
  replace k5 : r 5 = sp + 156#64 := k5
  replace k12 : r 12 = sp + 168#64 := k12
  have r3 : r 3 = script := k3.trans body
  have low := Counts.low (n := code.length) (by omega)
  have none : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  rcases form with ⟨size, le, rfl⟩ | ⟨size, base⟩
  · have value := Counts.value (n := code.length) (by omega)
    have direct := Counts.inline (n := code.length) (by omega)
    x86_walk linked ex room [top, r3, k5, k12, size, low, none, value, direct, le,
      Counts.low28, decide_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [linkSlot_eq], ?_, ?_⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [linkSlot_eq]; rfl
    · exact saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩
    all_goals simp [put_apply, BitVec.add_comm]
  · have low29 := Counts.low (n := code.length + 29) (by omega)
    have value := Counts.value (n := code.length + 29) (by omega)
    have direct := Counts.inline (n := code.length + 29) (by omega)
    have signed := Counts.signed (n := code.length) (by omega)
    x86_walk linked ex room [top, r3, k5, k12, size, base, low, low29, none, value, direct,
      signed, Counts.unbias, Counts.biased, Counts.low28, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [linkSlot_eq], ?_, ?_⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [linkSlot_eq]; rfl
    · exact saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩
    all_goals simp [put_apply, BitVec.add_comm]

/-- The test for OP_CODESEPARATOR. -/
theorem separator_test (op : UInt8) : (word op.toNat == 171#64) = decide (op = 0xab) := by
  have byte : op.toNat < 256 := op.toNat_lt
  rw [show (171#64 : Word) = word 171 from rfl, Counts.same (by omega) (by decide)]
  exact decide_eq_decide.mpr ⟨fun eq => UInt8.toNat_inj.mp eq, fun eq => eq ▸ rfl⟩

/-- A token other than OP_CODESEPARATOR stays in the open piece. -/
theorem copyMore {op : UInt8} (h : Point sp fs m rs (copying g sp) 592#64 t)
    (env : Env p sp t.mem) (yes : t.regs 0 = 1) (other : op ≠ 0xab)
    (name : readLE t.mem (sp + 156#64) 4 = word op.toNat) :
    CheckedArrives p t (fun u =>
      Point sp fs m rs (copying g sp) 617#64 u ∧ u.mem = t.mem) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, df, change⟩ := h
  replace top : r 4 = sp := top
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  have byte : op.toNat < 256 := op.toNat_lt
  have low := Counts.low (n := op.toNat) (by omega)
  have same := (separator_test op).trans (decide_eq_false other)
  have c171 : BitVec.zeroExtend 64 (BitVec.truncate 32 171#64) = 171#64 := by decide
  x86_steps 2 linked ex room [top, yes, name, low, c171, same, found_test,
    Bool.false_eq_true, ↓reduceIte] 617
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, kept, rfl, df, change⟩, rfl⟩

/-- A four-byte read gives the low half of the word at the same address. -/
theorem low_half (m : Memory) (a : Word) :
    readLE m a 4 = BitVec.zeroExtend 64 (BitVec.truncate 32 (readLE m a 8)) := by
  simp only [readLE, BitVec.truncate, BitVec.zeroExtend]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp

/-- The length of a piece that ends one byte before the cursor. -/
theorem piece_before (start : Word) (lt : a < b) (small : b - a - 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (~~~BitVec.zeroExtend 64
        (BitVec.truncate 32 (start + word a)))) +
      BitVec.zeroExtend 64 (BitVec.truncate 32 (start + word b)))))) = word (b - a - 1) := by
  have eq : start + word b = start + word a + 1#64 + word (b - a - 1) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, show (1#64 : Word) = word 1 from rfl, Counts.add,
      Counts.add]
    congr 2
    omega
  have bound : word (b - a - 1) < 2147483648#64 := by
    rw [BitVec.lt_def, Counts.value (by omega)]
    exact small
  rw [eq]
  generalize start + word a = x at *
  generalize word (b - a - 1) = y at *
  bv_decide

/-- OP_CODESEPARATOR closes the open piece, and the piece is written. -/
theorem copySkip (h : Point sp fs m rs (copying g sp) 592#64 t)
    (env : Env p sp t.mem) (yes : t.regs 0 = 1) (hash : g 13 = ctx)
    (name : readLE t.mem (sp + 156#64) 4 = word (0xab : UInt8).toNat)
    (start : readLE t.mem (sp + 8#64) 8 = data + word a)
    (cursor : readLE t.mem (sp + 168#64) 8 = data + word b) (lt : a < b)
    (small : b - a - 1 < 2 ^ 31) :
    CheckedArrives p t (fun u => Call .write sp fs (copying g sp) t.mem ctx 1243#64 u ∧
      u.regs 6 = data + word a ∧ u.regs 2 = word (b - a - 1)) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have r13 : r 13 = ctx := k13.trans hash
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  have low := Counts.low (n := (0xab : UInt8).toNat) (by decide)
  have same := (separator_test 0xab).trans (decide_eq_true rfl)
  have c171 : BitVec.zeroExtend 64 (BitVec.truncate 32 171#64) = 171#64 := by decide
  have size := piece_before data lt small
  have half := (low_half mem (sp + 168#64)).trans (congrArg (fun x : Word =>
    BitVec.zeroExtend 64 (BitVec.truncate 32 x)) cursor)
  x86_walk linked ex room [top, yes, r13, name, low, c171, same, start, half, found_test,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [link_eq], by rw [link_eq]; rfl, rfl,
    saved_all.mpr ⟨k3, k5, k12, r13.trans hash.symm, k14, k15⟩⟩, rfl, size⟩

/-- The next piece starts behind the separator. -/
theorem copyNext (h : Point sp fs m rs (copying g sp) 1243#64 t) (env : Env p sp t.mem)
    (cursor : readLE t.mem (sp + 168#64) 8 = cur) :
    CheckedArrives p t (fun u => u.pc = here + 617#64 ∧ u.regs 4 = sp ∧ u.fsBase = fs ∧
      (∀ j ∈ saved, u.regs j = copying g sp j) ∧
      u.mem = storeLE 8 t.mem (sp + 8#64) cur) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  x86_steps 2 linked ex room [top, cursor] 617
  exact ⟨by dsimp only; decide, _, .refl, rfl, top, rfl,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩, rfl⟩

/-- When no token is left and the open piece starts at the end of the
script, nothing more is written. -/
theorem copyEmpty (h : Point sp fs m rs (copying g sp) 592#64 t) (env : Env p sp t.mem)
    (obj : Script p sp t.mem script data code) (body : g 3 = script) (no : t.regs 0 = 0)
    (start : readLE t.mem (sp + 8#64) 8 = data + word code.length) :
    CheckedArrives p t (fun u =>
      Point sp fs m rs (copying g sp) 903#64 u ∧ u.mem = t.mem) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, df, change⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  obtain ⟨a28, a0, form⟩ := script_reads obj
  have short := obj.small
  dsimp only at *
  have r3 : r 3 = script := k3.trans body
  have low := Counts.low (n := code.length) (by omega)
  rcases form with ⟨size, le, rfl⟩ | ⟨size, base⟩
  · have value := Counts.value (n := code.length) (by omega)
    have direct := Counts.inline (n := code.length) (by omega)
    have order : word code.length + script = script + word code.length := BitVec.add_comm ..
    x86_steps 3 linked ex room [top, no, r3, size, low, value, direct, le, start, order,
      ended_test, beq_self_eq_true, Counts.low28, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] 903
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩,
      rfl, df, change⟩, rfl⟩
  · have low29 := Counts.low (n := code.length + 29) (by omega)
    have value := Counts.value (n := code.length + 29) (by omega)
    have direct := Counts.inline (n := code.length + 29) (by omega)
    have signed := Counts.signed (n := code.length) (by omega)
    have order : word code.length + data = data + word code.length := BitVec.add_comm ..
    x86_steps 4 linked ex room [top, no, r3, size, base, low, low29, value, direct, start, order,
      ended_test, beq_self_eq_true, signed, Counts.unbias, Counts.biased, Counts.low28,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] 903
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩,
      rfl, df, change⟩, rfl⟩

/-- When no token is left, the open piece is written up to the cursor. -/
theorem copyLast (h : Point sp fs m rs (copying g sp) 592#64 t) (env : Env p sp t.mem)
    (obj : Script p sp t.mem script data code) (body : g 3 = script) (hash : g 13 = ctx)
    (no : t.regs 0 = 0) (some : a < code.length)
    (start : readLE t.mem (sp + 8#64) 8 = data + word a)
    (cursor : readLE t.mem (sp + 168#64) 8 = data + word b) (le : a ≤ b) (fit : b ≤ code.length) :
    CheckedArrives p t (fun u => Call .write sp fs (copying g sp) t.mem ctx 903#64 u ∧
      u.regs 6 = data + word a ∧ u.regs 2 = word (b - a)) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, df, change⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  obtain ⟨a28, a0, form⟩ := script_reads obj
  have short := obj.small
  dsimp only at *
  have r3 : r 3 = script := k3.trans body
  have r13 : r 13 = ctx := k13.trans hash
  have low := Counts.low (n := code.length) (by omega)
  have size1 := Counts.signed (n := b - a) (by omega)
  have piece : data + (word b + -(data + word a)) = word (b - a) := by
    rw [← BitVec.add_assoc, ← BitVec.sub_eq_add_neg,
      ← Counts.span (data + word a) (b - a), BitVec.add_assoc, Counts.add, Nat.add_sub_cancel' le]
  have apart : (data + word code.length == data + word a) = false := by
    have := Counts.differ (data + word a) (n := code.length - a) (by omega) (by omega)
    rwa [BitVec.add_assoc, Counts.add, Nat.add_sub_cancel' some.le] at this
  rcases form with ⟨size, small, rfl⟩ | ⟨size, base⟩
  · have value := Counts.value (n := code.length) (by omega)
    have direct := Counts.inline (n := code.length) (by omega)
    have order : word code.length + script = script + word code.length := BitVec.add_comm ..
    x86_walk linked ex room [top, no, r3, r13, size, low, value, direct, small, start, cursor,
      order, apart, ended_test, Counts.low28, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] 903
    refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [link_eq], by rw [link_eq]; rfl, rfl,
      saved_all.mpr ⟨k3, k5, k12, r13.trans hash.symm, k14, k15⟩⟩, rfl, ?_⟩
    exact (congrArg (fun x => BitVec.signExtend 64 (BitVec.truncate 32 x)) piece).trans size1
  · have low29 := Counts.low (n := code.length + 29) (by omega)
    have value := Counts.value (n := code.length + 29) (by omega)
    have direct := Counts.inline (n := code.length + 29) (by omega)
    have signed := Counts.signed (n := code.length) (by omega)
    have order : word code.length + data = data + word code.length := BitVec.add_comm ..
    x86_walk linked ex room [top, no, r3, r13, size, base, low, low29, value, direct, start, cursor,
      order, apart, ended_test, signed, Counts.unbias, Counts.biased, Counts.low28,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] 903
    refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [link_eq], by rw [link_eq]; rfl, rfl,
      saved_all.mpr ⟨k3, k5, k12, r13.trans hash.symm, k14, k15⟩⟩, rfl, ?_⟩
    exact (congrArg (fun x => BitVec.signExtend 64 (BitVec.truncate 32 x)) piece).trans size1

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
