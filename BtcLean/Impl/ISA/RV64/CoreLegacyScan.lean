import BtcLean.Impl.ISA.Core.ScriptObject
import BtcLean.Impl.ISA.RV64.CoreLegacyServe
import BtcLean.Impl.ISA.RV64.CoreReader
import BtcLean.Impl.ISA.RV64.CoreWalk
import BtcLean.Impl.ISA.X86.CountTests

/-!
  # The script length in RV64 legacy signature hashing

  The serializer reads the script twice. The first pass counts the tokens
  that are OP_CODESEPARATOR. Its loop has one copy for an inline script and
  one for an external script.

  Checked claims:
  * Each pass of the loop asks GetScriptOp for the next token of the script.
  * The count grows by one exactly at OP_CODESEPARATOR.
  * The length less the count goes to the CompactSize writer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages (coreRV64GetOpBase)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service saved)
open Eval.WitnessHash
open CoreSpend (Room Calling field_access first_access)
open X86 (Counts.low Counts.value Counts.signed Counts.add Counts.same)

set_option maxRecDepth 65536

variable {p : Permissions} {sp script tx data gp tp : Word} {m : Memory} {r : Nat → Word}
  {i j : Nat} {ext : Bool} {code : List UInt8} {cnt : Nat}

/-- The stack block in the form used by the walk tactics. -/
theorem stackRoom (h : Env p sp m) : Room p 4096 832 0 sp := by
  have eq : sp - BitVec.ofNat 64 4096 = sp + below.1 := below_eq sp
  exact ⟨h.aligned, eq ▸ h.read, eq ▸ h.write⟩

/-- A script object that SignatureHash reads. -/
abbrev Script (p : Permissions) (sp : Word) := Core.ScriptObject p.readable zone sp

/-- The size field of a script with `n` bytes. -/
def sizeOf (ext : Bool) (n : Nat) : Nat := if ext then n + 29 else n

/-- The object is inline or external as `ext` says. -/
structure Form (m : Memory) (script data : Word) (n : Nat) (ext : Bool) : Prop where
  /-- The size field. -/
  size : readLE m (script + 28#64) 4 = word (sizeOf ext n)
  /-- An inline script lies in the object. -/
  inline : ext = false → n ≤ 28 ∧ script = data
  /-- An external script is behind a pointer. -/
  external : ext = true → readLE m script 8 = data

/-- Every script object has one of the forms. -/
theorem script_form (h : Script p sp m script data code) :
    ∃ ext, Form m script data code.length ext := by
  rcases h.form with ⟨size, le, eq⟩ | ⟨size, base⟩
  · exact ⟨false, size, fun _ => ⟨le, eq⟩, by simp⟩
  · exact ⟨true, size, by simp, fun _ => base⟩

/-- The registers that stay fixed while one input is written. -/
structure Live (sp script tx gp tp : Word) (i j : Nat) (r : Nat → Word) : Prop where
  /-- The stack pointer. -/
  top : r 2 = sp
  /-- The global pointer. -/
  gp : r 3 = gp
  /-- The thread pointer. -/
  tp : r 4 = tp
  /-- The script object. -/
  script : r 8 = script
  /-- The address of the opcode. -/
  name : r 9 = sp + 156#64
  /-- The address of the cursor. -/
  iter : r 18 = sp + 168#64
  /-- OP_CODESEPARATOR. -/
  mark : r 19 = 171#64
  /-- The hash context. -/
  hash : r 20 = sp + mainAt
  /-- The transaction. -/
  tx : r 21 = tx
  /-- The position of the input. -/
  index : r 22 = word j
  /-- The distance of its record. -/
  dist : r 24 = word (104 * j)
  /-- The index of the signed input. -/
  signed : r 27 = word i

/-- These registers. -/
def steady : List Nat := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 24, 27]

/-- The record depends only on them. -/
theorem Live.same {q : Nat → Word} (h : Live sp script tx gp tp i j r)
    (eq : ∀ n ∈ steady, q n = r n) : Live sp script tx gp tp i j q :=
  ⟨(eq 2 (by decide)).trans h.top, (eq 3 (by decide)).trans h.gp, (eq 4 (by decide)).trans h.tp,
    (eq 8 (by decide)).trans h.script, (eq 9 (by decide)).trans h.name,
    (eq 18 (by decide)).trans h.iter, (eq 19 (by decide)).trans h.mark,
    (eq 20 (by decide)).trans h.hash, (eq 21 (by decide)).trans h.tx,
    (eq 22 (by decide)).trans h.index, (eq 24 (by decide)).trans h.dist,
    (eq 27 (by decide)).trans h.signed⟩

/-- The head of the counting loop. -/
def countHead (ext : Bool) : Word := if ext then 414#64 else 382#64

/-- The return address of its reader call. -/
def countBack (ext : Bool) : Word := if ext then 430#64 else 400#64

/-- The size field as loaded. -/
theorem size_signed {n : Nat} (small : n < 2 ^ 30) :
    BitVec.signExtend 64 (BitVec.truncate 32 (word (sizeOf ext n))) = word (sizeOf ext n) :=
  Counts.signed (by unfold sizeOf; split <;> omega)

/-- The serializer finds the first byte of the script and starts counting. -/
theorem startSite (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (obj : Script p sp m script data code) (align : script.toNat % 8 = 0)
    (small : code.length < 2 ^ 30) (form : Form m script data code.length ext) :
    CheckedArrives p ⟨here + 358, r, m⟩ (fun t => t.pc = here + countHead ext ∧
      t.mem = storeLE 8 m (sp + 168#64) data ∧ Live sp script tx gp tp i j t.regs ∧
      t.regs 23 = 28 ∧ t.regs 25 = data ∧ t.regs 26 = 0 ∧
      t.regs 15 = word (sizeOf ext code.length)) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have sign := size_signed (ext := ext) small
  have size := form.size
  have a28 := field_access obj.object.1 align 28#64 4 (by decide) (by decide)
  have a0 := first_access obj.object.1 align 8 (by decide) (by decide)
  have same : Live sp script tx gp tp i j r := live
  obtain ⟨top, -, -, r8, -, -, -, -, -, -, -, -⟩ := live
  cases ext with
  | false =>
    obtain ⟨le, rfl⟩ := form.inline rfl
    have value := Counts.value (n := code.length) (by omega)
    simp only [sizeOf, Bool.false_eq_true, ↓reduceIte] at size sign ⊢
    rv_steps 3 linked ex room [top, r8, size, sign, value, Nat.not_lt.mpr le, le] 372 382
    exact ⟨_, .refl, rfl, rfl, same.same (by simp [steady, put_apply]), rfl, rfl, rfl, rfl⟩
  | true =>
    have base := form.external rfl
    have value := Counts.value (n := code.length + 29) (by omega)
    simp only [sizeOf, ↓reduceIte] at size sign ⊢
    have big : 28 < code.length + 29 := by omega
    have no : ¬ code.length + 29 ≤ 28 := by omega
    rv_steps 4 linked ex room [top, r8, size, sign, value, base, big, no] 372 414
    exact ⟨_, .refl, rfl, rfl, same.same (by simp [steady, put_apply]), rfl, rfl, rfl, rfl⟩

/-- A shift pair keeps a small count. -/
theorem shift_pair {n : Nat} (small : n < 2 ^ 31) : (word n <<< 32) >>> 32 = word n := by
  have low : (word n <<< 32) >>> 32 = ((word n).truncate 32).zeroExtend 64 := by bv_decide
  rw [low]
  exact Counts.low (by omega)

/-- An external size field less its bias. -/
theorem unbiased (n : Nat) : word (n + 29) + 18446744073709551587#64 = word n := by
  rw [← Counts.add, BitVec.add_assoc]
  exact BitVec.add_zero _

/-- The loop head passes the cursor and the end of the script to
GetScriptOp. -/
theorem countAsk (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (obj : Script p sp m script data code) (align : script.toNat % 8 = 0)
    (small : code.length < 2 ^ 30) (form : Form m script data code.length ext)
    (field : r 15 = word (sizeOf ext code.length)) :
    CheckedArrives p ⟨here + countHead ext, r, m⟩ (fun t =>
      Calling sp r m coreRV64GetOpBase (here + countBack ext) t ∧ t.regs 10 = sp + 168#64 ∧
      t.regs 11 = data + word code.length ∧ t.regs 12 = sp + 156#64 ∧ t.regs 13 = 0) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have a0 := first_access obj.object.1 align 8 (by decide) (by decide)
  obtain ⟨top, -, -, r8, r9, r18, -, -, -, -, -, -⟩ := live
  cases ext with
  | false =>
    obtain ⟨le, rfl⟩ := form.inline rfl
    simp only [sizeOf, countHead, countBack, Bool.false_eq_true, ↓reduceIte] at field ⊢
    rv_steps 1 linked ex room [top, r8, r9, r18, field, shift_pair (n := code.length) (by omega)]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl, rfl,
      rfl, rfl⟩
  | true =>
    have base := form.external rfl
    simp only [sizeOf, countHead, countBack, ↓reduceIte] at field ⊢
    rv_steps 1 linked ex room [top, r8, r9, r18, field, base, unbiased,
      Counts.signed (n := code.length) (by omega)]
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by simp [saved, put_apply]⟩, rfl, rfl,
      rfl, rfl⟩

/-- The test for OP_CODESEPARATOR. -/
theorem separator_test (op : UInt8) : (word op.toNat == 171#64) = decide (op = 0xab) := by
  have byte : op.toNat < 256 := op.toNat_lt
  rw [show (171#64 : Word) = word 171 from rfl, Counts.same (by omega) (by decide)]
  exact decide_eq_decide.mpr ⟨fun eq => UInt8.toNat_inj.mp eq, fun eq => eq ▸ rfl⟩

/-- After a token the count includes it if it is OP_CODESEPARATOR. -/
theorem countMore {op : UInt8} (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (obj : Script p sp m script data code) (align : script.toNat % 8 = 0)
    (small : code.length < 2 ^ 30) (form : Form m script data code.length ext)
    (r23 : r 23 = 28) (r26 : r 26 = word cnt) (few : cnt < 2 ^ 30)
    (yes : r 10 = 1) (name : readLE m (sp + 156#64) 4 = word op.toNat) :
    CheckedArrives p ⟨here + countBack ext, r, m⟩ (fun t => t.pc = here + countHead ext ∧
      t.mem = m ∧ Live sp script tx gp tp i j t.regs ∧ t.regs 23 = 28 ∧ t.regs 25 = r 25 ∧
      t.regs 26 = word (cnt + if op = 0xab then 1 else 0) ∧
      t.regs 15 = word (sizeOf ext code.length)) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have sign := size_signed (ext := ext) small
  have size := form.size
  have a28 := field_access obj.object.1 align 28#64 4 (by decide) (by decide)
  have byte : op.toNat < 256 := op.toNat_lt
  have low := Counts.signed (n := op.toNat) (by omega)
  have test := separator_test op
  have more : word cnt + 1#64 = word (cnt + 1) := Counts.add cnt 1
  have fit := Counts.signed (n := cnt + 1) (by omega)
  have same : Live sp script tx gp tp i j r := live
  obtain ⟨top, -, -, r8, -, -, r19, -, -, -, -, -⟩ := live
  have one : (1#64 == 0#64) = false := by decide
  have two : (1#64 != 0#64) = true := by decide
  by_cases sep : op = 0xab
  · replace test := test.trans (decide_eq_true sep)
    rw [ite_eq_left sep]
    cases ext with
    | false =>
      obtain ⟨le, rfl⟩ := form.inline rfl
      have value := Counts.value (n := code.length) (by omega)
      simp only [sizeOf, countHead, countBack, Bool.false_eq_true, ↓reduceIte] at size sign ⊢
      rv_steps 4 linked ex room [top, r8, r19, r23, r26, yes, one, two, name, low, test, more, fit,
        size, sign, value, le, Nat.not_lt.mpr le] 402 382 410
      exact ⟨_, .refl, rfl, rfl, same.same (by simp [steady, put_apply]), r23, rfl, rfl, rfl⟩
    | true =>
      have value := Counts.value (n := code.length + 29) (by omega)
      have big : 28 < code.length + 29 := by omega
      have no : ¬ code.length + 29 ≤ 28 := by omega
      simp only [sizeOf, countHead, countBack, ↓reduceIte] at size sign ⊢
      rv_steps 4 linked ex room [top, r8, r19, r23, r26, yes, one, two, name, low, test, more, fit,
        size, sign, value, big, no] 402 410 414
      exact ⟨_, .refl, rfl, rfl, same.same (by simp [steady, put_apply]), r23, rfl, rfl, rfl⟩
  · replace test := test.trans (decide_eq_false sep)
    rw [ite_eq_right sep]
    cases ext with
    | false =>
      obtain ⟨le, rfl⟩ := form.inline rfl
      have value := Counts.value (n := code.length) (by omega)
      simp only [sizeOf, countHead, countBack, Bool.false_eq_true, ↓reduceIte] at size sign ⊢
      rv_steps 4 linked ex room [top, r8, r19, r23, r26, yes, one, two, name, low, test,
        size, sign, value, le, Nat.not_lt.mpr le] 402 382 410
      exact ⟨_, .refl, rfl, rfl, same.same (by simp [steady, put_apply]), r23, rfl, r26, rfl⟩
    | true =>
      have value := Counts.value (n := code.length + 29) (by omega)
      have big : 28 < code.length + 29 := by omega
      have no : ¬ code.length + 29 ≤ 28 := by omega
      simp only [sizeOf, countHead, countBack, ↓reduceIte] at size sign ⊢
      rv_steps 4 linked ex room [top, r8, r19, r23, r26, yes, one, two, name, low, test,
        size, sign, value, big, no] 402 410 414
      exact ⟨_, .refl, rfl, rfl, same.same (by simp [steady, put_apply]), r23, rfl, r26, rfl⟩

/-- The difference of two counts. -/
theorem word_sub {a b : Nat} (le : b ≤ a) : word a - word b = word (a - b) := by
  rw [← X86.Counts.span (word b) (a - b), Counts.add, Nat.add_sub_cancel' le]

/-- After the last token the script length less the count goes to the
CompactSize writer. -/
theorem countDone (env : Env p sp m) (live : Live sp script tx gp tp i j r)
    (obj : Script p sp m script data code) (align : script.toNat % 8 = 0)
    (small : code.length < 2 ^ 30) (form : Form m script data code.length ext)
    (r25 : r 25 = data) (r26 : r 26 = word cnt) (le : cnt ≤ code.length) (no : r 10 = 0) :
    CheckedArrives p ⟨here + countBack ext, r, m⟩ (fun t =>
      Call .count sp t.regs m (sp + mainAt) 460#64 t ∧ Live sp script tx gp tp i j t.regs ∧
      t.regs 25 = data ∧ t.regs 11 = word (code.length - cnt)) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have sign := size_signed (ext := ext) small
  have size := form.size
  have a28 := field_access obj.object.1 align 28#64 4 (by decide) (by decide)
  have none : (0#64 == 0#64) = true := by decide
  have none2 : (0#64 != 0#64) = false := by decide
  have diff := word_sub le
  have fit := Counts.signed (n := code.length - cnt) (by omega)
  have pair := shift_pair (n := code.length - cnt) (by omega)
  have same : Live sp script tx gp tp i j r := live
  obtain ⟨top, -, -, r8, -, -, -, r20, -, -, -, -⟩ := live
  cases ext with
  | false =>
    obtain ⟨le, rfl⟩ := form.inline rfl
    have value := Counts.value (n := code.length) (by omega)
    simp only [sizeOf, countBack, Bool.false_eq_true, ↓reduceIte] at size sign ⊢
    rv_steps 3 linked ex room [top, r8, r20, r26, no, none, diff, fit, pair,
      size, sign, value, le, Nat.not_lt.mpr le] 432 442
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
      same.same (by simp [steady, put_apply]), r25, rfl⟩
  | true =>
    have value := Counts.value (n := code.length + 29) (by omega)
    have big : 28 < code.length + 29 := by omega
    have out : ¬ code.length + 29 ≤ 28 := by omega
    have back := Counts.signed (n := code.length) (by omega)
    simp only [sizeOf, countBack, ↓reduceIte] at size sign ⊢
    rv_steps 4 linked ex room [top, r8, r20, r26, no, none2, diff, fit, pair, unbiased, back,
      size, sign, value, big, out] 432 442
    exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
      same.same (by simp [steady, put_apply]), r25, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreLegacy
