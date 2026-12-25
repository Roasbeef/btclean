import BtcLean.Impl.ISA.RV64.CoreLegacyScan

/-!
  # The script bytes in RV64 legacy signature hashing

  The second pass writes the script in pieces and leaves out every
  OP_CODESEPARATOR. An open piece reaches from the last separator to the
  cursor of GetScriptOp.

  Checked claims:
  * A separator closes the open piece, and the next piece starts behind it.
  * After the last token the rest of the open piece is written.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages (coreRV64GetOpBase)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service saved)
open Eval.WitnessHash
open CoreSpend (Room Calling field_access first_access)
open X86 (Counts.value Counts.signed Counts.add Counts.span)

set_option maxRecDepth 65536

variable {p : Permissions} {sp script tx data gp tp cur : Word} {m : Memory} {r : Nat → Word}
  {i j a b : Nat} {ext : Bool} {code : List UInt8}

/-- The return address of the second reader call. -/
def copyBack (ext : Bool) : Word := if ext then 514#64 else 484#64

/-- The second pass starts at the first byte again. -/
theorem copyStart (env : Env p sp m) (live : Live sp script tx gp tp i j r) (r25 : r 25 = data) :
    CheckedArrives p ⟨here + 460, r, m⟩ (fun t => t.pc = here + 492 ∧
      t.mem = storeLE 8 m (sp + 168#64) data ∧ Live sp script tx gp tp i j t.regs ∧
      t.regs 23 = 28 ∧ t.regs 25 = data) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  rv_steps 2 linked ex room [top, r25] 492
  exact ⟨_, .refl, rfl, rfl, live.same (by simp [steady, put_apply]), rfl, r25⟩

/-- The loop head passes the cursor and the end of the script to
GetScriptOp. -/
theorem copyAsk (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (obj : Script p sp m script data code) (align : script.toNat % 8 = 0)
    (small : code.length < 2 ^ 30) (form : Form m script data code.length ext)
    (r23 : r 23 = 28) :
    CheckedArrives p ⟨here + 492, r, m⟩ (fun t =>
      Calling sp r m coreRV64GetOpBase (here + copyBack ext) t ∧ t.regs 10 = sp + 168#64 ∧
      t.regs 11 = data + word code.length ∧ t.regs 12 = sp + 156#64 ∧ t.regs 13 = 0) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have sign := size_signed (ext := ext) small
  have size := form.size
  have a28 := field_access obj.object.1 align 28#64 4 (by decide) (by decide)
  have a0 := first_access obj.object.1 align 8 (by decide) (by decide)
  obtain ⟨top, -, -, r8, r9, r18, -, -, -, -, -, -⟩ := live
  cases ext with
  | false =>
    obtain ⟨le, rfl⟩ := form.inline rfl
    have value := Counts.value (n := code.length) (by omega)
    simp only [sizeOf, copyBack, Bool.false_eq_true, ↓reduceIte] at size sign ⊢
    rv_steps 2 linked ex room [top, r8, r9, r18, r23, size, sign, value, le, Nat.not_lt.mpr le,
      shift_pair (n := code.length) (by omega)]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl, rfl,
      rfl, rfl⟩
  | true =>
    have base := form.external rfl
    have value := Counts.value (n := code.length + 29) (by omega)
    have big : 28 < code.length + 29 := by omega
    have out : ¬ code.length + 29 ≤ 28 := by omega
    simp only [sizeOf, copyBack, ↓reduceIte] at size sign ⊢
    rv_steps 2 linked ex room [top, r8, r9, r18, r23, size, sign, value, big, out, base, unbiased,
      Counts.signed (n := code.length) (by omega)]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl, rfl,
      rfl, rfl⟩

/-- A token other than OP_CODESEPARATOR stays in the open piece. -/
theorem copyMore {op : UInt8} (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (yes : r 10 = 1) (other : op ≠ 0xab) (name : readLE m (sp + 156#64) 4 = word op.toNat) :
    CheckedArrives p ⟨here + copyBack ext, r, m⟩ (fun t => t.pc = here + 492 ∧ t.mem = m ∧
      Live sp script tx gp tp i j t.regs ∧ t.regs 23 = r 23 ∧ t.regs 25 = r 25) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have byte : op.toNat < 256 := op.toNat_lt
  have low := Counts.signed (n := op.toNat) (by omega)
  have test := (separator_test op).trans (decide_eq_false other)
  have one : (1#64 == 0#64) = false := by decide
  have two : (1#64 != 0#64) = true := by decide
  have top := live.top
  have r19 := live.mark
  cases ext <;> simp only [copyBack, Bool.false_eq_true, ↓reduceIte]
  all_goals
    rv_steps 2 linked ex room [top, r19, yes, one, two, name, low, test] 486 492
    exact ⟨_, .refl, rfl, rfl, live.same (by simp [steady, put_apply]), rfl, rfl⟩

/-- The length of a piece that ends one byte before the cursor. -/
theorem piece_before (start : Word) (lt : a < b) (small : b - a - 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.truncate 32 (start + word b - (start + word a) +
      18446744073709551615#64)) = word (b - a - 1) := by
  have eq : start + word b - (start + word a) + 18446744073709551615#64 = word (b - a - 1) := by
    have one : start + word b = start + word a + (word (b - a - 1) + 1#64) := by
      rw [show (1#64 : Word) = word 1 from rfl, Counts.add, BitVec.add_assoc, Counts.add]
      congr 2
      omega
    rw [one]
    generalize start + word a = x
    generalize word (b - a - 1) = y
    bv_decide
  rw [eq, Counts.signed small]

/-- OP_CODESEPARATOR closes the open piece, and the piece is written. -/
theorem copySkip (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (yes : r 10 = 1) (name : readLE m (sp + 156#64) 4 = word (0xab : UInt8).toNat)
    (r25 : r 25 = data + word a) (cursor : readLE m (sp + 168#64) 8 = data + word b) (lt : a < b)
    (small : b - a - 1 < 2 ^ 31) :
    CheckedArrives p ⟨here + copyBack ext, r, m⟩ (fun t =>
      Call .write sp t.regs m (sp + mainAt) 930#64 t ∧ Live sp script tx gp tp i j t.regs ∧
      t.regs 23 = r 23 ∧ t.regs 11 = data + word a ∧ t.regs 12 = word (b - a - 1)) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have low := Counts.signed (n := (0xab : UInt8).toNat) (by decide)
  have test := (separator_test 0xab).trans (decide_eq_true rfl)
  have one : (1#64 == 0#64) = false := by decide
  have two : (1#64 != 0#64) = true := by decide
  have top := live.top
  have r19 := live.mark
  have r20 := live.hash
  have piece := piece_before data lt small
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc] at piece
  cases ext <;> simp only [copyBack, Bool.false_eq_true, ↓reduceIte]
  all_goals
    rv_steps 3 linked ex room [top, r19, r20, r25, yes, one, two, name, low, test, cursor] 486
    exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
      live.same (by simp [steady, put_apply]), rfl, rfl, piece⟩

/-- The next piece starts behind the separator. -/
theorem copyNext (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (cursor : readLE m (sp + 168#64) 8 = cur) :
    CheckedArrives p ⟨here + 930, r, m⟩ (fun t => t.pc = here + 492 ∧ t.mem = m ∧
      Live sp script tx gp tp i j t.regs ∧ t.regs 23 = r 23 ∧ t.regs 25 = cur) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  rv_steps 1 linked ex room [top, cursor] 492
  exact ⟨_, .refl, rfl, rfl, live.same (by simp [steady, put_apply]), rfl, rfl⟩

/-- When no token is left and the open piece starts at the end of the
script, nothing more is written. -/
theorem copyEmpty (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (obj : Script p sp m script data code) (align : script.toNat % 8 = 0)
    (small : code.length < 2 ^ 30) (form : Form m script data code.length ext)
    (none : r 10 = 0) (r25 : r 25 = data + word code.length) :
    CheckedArrives p ⟨here + copyBack ext, r, m⟩ (fun t => t.pc = here + 656 ∧ t.mem = m ∧
      Live sp script tx gp tp i j t.regs) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have sign := size_signed (ext := ext) small
  have size := form.size
  have a28 := field_access obj.object.1 align 28#64 4 (by decide) (by decide)
  have a0 := first_access obj.object.1 align 8 (by decide) (by decide)
  have zero : (0#64 == 0#64) = true := by decide
  have zero2 : (0#64 != 0#64) = false := by decide
  have same : Live sp script tx gp tp i j r := live
  obtain ⟨top, -, -, r8, -, -, -, -, -, -, -, -⟩ := live
  cases ext with
  | false =>
    obtain ⟨le, rfl⟩ := form.inline rfl
    have value := Counts.value (n := code.length) (by omega)
    have order : word code.length + script = script + word code.length := BitVec.add_comm ..
    simp only [sizeOf, copyBack, Bool.false_eq_true, ↓reduceIte] at size sign ⊢
    rv_steps 4 linked ex room [top, r8, r25, none, zero, size, sign, value, le,
      Nat.not_lt.mpr le, shift_pair (n := code.length) (by omega), order, beq_self_eq_true] 516 530
      656
    exact ⟨_, .refl, rfl, rfl, same.same (by simp [steady, put_apply])⟩
  | true =>
    have base := form.external rfl
    have value := Counts.value (n := code.length + 29) (by omega)
    have big : 28 < code.length + 29 := by omega
    have out : ¬ code.length + 29 ≤ 28 := by omega
    have order : word code.length + data = data + word code.length := BitVec.add_comm ..
    simp only [sizeOf, copyBack, ↓reduceIte] at size sign ⊢
    rv_steps 4 linked ex room [top, r8, r25, none, zero2, size, sign, value, big, out, base,
      unbiased, Counts.signed (n := code.length) (by omega), order, beq_self_eq_true] 516 530 656
    exact ⟨_, .refl, rfl, rfl, same.same (by simp [steady, put_apply])⟩

/-- When no token is left, the open piece is written up to the cursor. -/
theorem copyLast (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (obj : Script p sp m script data code) (align : script.toNat % 8 = 0)
    (small : code.length < 2 ^ 30) (form : Form m script data code.length ext)
    (none : r 10 = 0) (r25 : r 25 = data + word a) (some : a < code.length)
    (cursor : readLE m (sp + 168#64) 8 = data + word b) (le : a ≤ b) (fit : b ≤ code.length) :
    CheckedArrives p ⟨here + copyBack ext, r, m⟩ (fun t =>
      Call .write sp t.regs m (sp + mainAt) 548#64 t ∧ Live sp script tx gp tp i j t.regs ∧
      t.regs 11 = data + word a ∧ t.regs 12 = word (b - a)) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have sign := size_signed (ext := ext) small
  have size := form.size
  have a28 := field_access obj.object.1 align 28#64 4 (by decide) (by decide)
  have a0 := first_access obj.object.1 align 8 (by decide) (by decide)
  have zero : (0#64 == 0#64) = true := by decide
  have zero2 : (0#64 != 0#64) = false := by decide
  have piece : BitVec.signExtend 64 (BitVec.truncate 32 (data + word b - (data + word a))) =
      word (b - a) := by
    have eq : data + word b - (data + word a) = word (b - a) := by
      rw [← Counts.span (data + word a) (b - a), BitVec.add_assoc, Counts.add,
        Nat.add_sub_cancel' le]
    rw [eq]
    exact Counts.signed (by omega)
  have apart : (data + word code.length == data + word a) = false := by
    have := X86.Counts.differ (data + word a) (n := code.length - a) (by omega) (by omega)
    rwa [BitVec.add_assoc, Counts.add, Nat.add_sub_cancel' some.le] at this
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc] at piece
  have same : Live sp script tx gp tp i j r := live
  obtain ⟨top, -, -, r8, -, -, -, r20, -, -, -, -⟩ := live
  cases ext with
  | false =>
    obtain ⟨le, rfl⟩ := form.inline rfl
    have value := Counts.value (n := code.length) (by omega)
    have order : word code.length + script = script + word code.length := BitVec.add_comm ..
    simp only [sizeOf, copyBack, Bool.false_eq_true, ↓reduceIte] at size sign ⊢
    rv_steps 5 linked ex room [top, r8, r20, r25, none, zero, size, sign, value, le,
      Nat.not_lt.mpr le, shift_pair (n := code.length) (by omega), order, apart, cursor] 516 530
      656
    exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
      same.same (by simp [steady, put_apply]), rfl, piece⟩
  | true =>
    have base := form.external rfl
    have value := Counts.value (n := code.length + 29) (by omega)
    have big : 28 < code.length + 29 := by omega
    have out : ¬ code.length + 29 ≤ 28 := by omega
    have order : word code.length + data = data + word code.length := BitVec.add_comm ..
    simp only [sizeOf, copyBack, ↓reduceIte] at size sign ⊢
    rv_steps 5 linked ex room [top, r8, r20, r25, none, zero2, size, sign, value, big, out, base,
      unbiased, Counts.signed (n := code.length) (by omega), order, apart, cursor] 516 530 656
    exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
      same.same (by simp [steady, put_apply]), rfl, piece⟩

/-- Behind the last write the record goes on with its sequence. -/
theorem copyOut (env : Env p sp m) (live : Live sp script tx gp tp i j r) :
    CheckedArrives p ⟨here + 548, r, m⟩ (fun t => t.pc = here + 656 ∧ t.mem = m ∧
      Live sp script tx gp tp i j t.regs) := by
  have linked := env.text.1
  have ex := env.text.2
  rv_steps 1 linked ex linked [] 656
  exact ⟨_, .refl, rfl, rfl, live⟩

end BtcLean.Impl.ISA.RV64.CoreLegacy
