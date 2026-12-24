import BtcLean.Impl.ISA.Core.ScriptObject
import BtcLean.Impl.ISA.X86.CheckSigReader
import BtcLean.Impl.ISA.X86.WalkTactic
import BtcLean.Impl.ISA.X86.WitnessHashWriter
import BtcLean.Impl.ISA.X86.WitnessHashFields

/-!
  # Counting separators in x86-64 SignatureHash

  The legacy serializer writes the script code of the signed input. It
  first counts the OP_CODESEPARATOR tokens, because the length comes
  before the bytes. The loop reads one opcode after the other with
  GetScriptOp.

  Checked claims:
  * Each block reaches the next call with the right cursor and end.
  * The count grows only for OP_CODESEPARATOR.
  * The length passed on is the script length less the count.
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

variable {p : Permissions} {sp fs script data ctx : Word} {m : Memory}
  {rs : List (Word × Nat)} {g : Nat → Word} {t : State} {code : List UInt8} {cnt : Nat}

/-- The stack block in the form used by the walk tactic. -/
theorem Env.stackRoom (h : Env p sp m) : StackRoom p 4104 792 0 sp := by
  have eq : sp - BitVec.ofNat 64 4104 = sp + below.1 := by
    rw [BitVec.sub_eq_add_neg]
    exact congrArg (sp + ·) (by decide)
  exact ⟨h.aligned, eq ▸ h.read, eq ▸ h.write⟩

/-- A script object that SignatureHash reads. -/
abbrev Script (p : Permissions) (sp : Word) :=
  Core.ScriptObject (fun x => x.toNat < 2 ^ 47 ∧ p.readable x) zone sp

/-- The two reads of a script object. -/
theorem script_reads (h : Script p sp m script data code) :
    UserSpan p.readable (script + 28#64) 4 ∧ UserSpan p.readable script 8 ∧
    (readLE m (script + 28#64) 4 = word code.length ∧ code.length ≤ 28 ∧ script = data ∨
      readLE m (script + 28#64) 4 = word (code.length + 29) ∧ readLE m script 8 = data) :=
  ⟨(h.object.field 28 4 (by decide)).1, (h.object.head 8 (by decide)).1, h.form⟩

/-- The saved registers during the counting loop. -/
def counting (g : Nat → Word) (sp script : Word) (cnt : Nat) : Nat → Word := fun j =>
  if j = 3 then word cnt else if j = 5 then sp + 156#64 else if j = 12 then sp + 168#64
  else if j = 13 then script else g j

/-- The saved registers during the copying loop. -/
def copying (g : Nat → Word) (sp : Word) : Nat → Word := fun j =>
  if j = 5 then sp + 156#64 else if j = 12 then sp + 168#64 else g j

/-- The three locals written before the counting loop. -/
def scanned (m : Memory) (sp data ctx : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 8#64) data) (sp + 56#64) ctx) (sp + 168#64) data

/-- The serializer finds the first byte of the script and starts counting. -/
theorem startSite (h : Point sp fs m rs g 397#64 t) (env : Env p sp t.mem)
    (obj : Script p sp t.mem script data code) (body : g 3 = script) (hash : g 13 = ctx) :
    CheckedArrives p t (fun u => u.pc = here + 484#64 ∧ u.regs 4 = sp ∧ u.fsBase = fs ∧
      (∀ j ∈ saved, u.regs j = counting g sp script 0 j) ∧
      u.mem = scanned t.mem sp data ctx ∧
      u.regs 0 = resize false (readLE t.mem (script + 28#64) 4)) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have r3 : r 3 = script := k3.trans body
  have r13 : r 13 = ctx := k13.trans hash
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  obtain ⟨a28, a0, form⟩ := script_reads obj
  have short := obj.small
  dsimp only at *
  have own (j : Nat) (mem : j ∈ [14, 15]) : r j = g j := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact k14
    · exact List.mem_singleton.mp mem ▸ k15
  have low := Counts.low (n := code.length) (by omega)
  have none : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  rcases form with ⟨size, le, rfl⟩ | ⟨size, base⟩
  · have value := Counts.value (n := code.length) (by omega)
    have direct := Counts.inline (n := code.length) (by omega)
    x86_steps 5 linked ex room [top, r3, r13, size, low, none, value, direct, le, Counts.low28,
      decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] 484
    refine ⟨by dsimp only; decide, _, .refl, rfl, ?_, rfl, ?_, rfl, ?_⟩
    · simp [put_apply, top]
    · simp [saved, put_apply, counting, own]
    · simp [put_apply]
  · have low29 := Counts.low (n := code.length + 29) (by omega)
    have value := Counts.value (n := code.length + 29) (by omega)
    have direct := Counts.inline (n := code.length + 29) (by omega)
    x86_steps 6 linked ex room [top, r3, r13, size, base, low, low29, none, value, direct,
      Counts.biased, Counts.low28, Bool.not_false, ↓reduceIte] 484
    refine ⟨by dsimp only; decide, _, .refl, rfl, ?_, rfl, ?_, rfl, ?_⟩
    · simp [put_apply, top]
    · simp [saved, put_apply, counting, own]
    · simp [put_apply]

/-- The loop head passes the cursor and the end of the script to
GetScriptOp. -/
theorem countAsk (h : Point sp fs m rs (counting g sp script cnt) 484#64 t) (env : Env p sp t.mem)
    (obj : Script p sp t.mem script data code)
    (raw : t.regs 0 = resize false (readLE t.mem (script + 28#64) 4)) :
    CheckedArrives p t (fun u =>
      Calling sp fs (counting g sp script cnt) t.mem coreAMD64GetOpBase (here + 517#64) u ∧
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
  replace k13 : r 13 = script := k13
  replace raw : r 0 = BitVec.zeroExtend 64
    (BitVec.truncate 32 (readLE mem (script + 28#64) 4)) := raw
  have low := Counts.low (n := code.length) (by omega)
  have none : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  rcases form with ⟨size, le, rfl⟩ | ⟨size, base⟩
  · have value := Counts.value (n := code.length) (by omega)
    have direct := Counts.inline (n := code.length) (by omega)
    x86_walk linked ex room [top, raw, k5, k12, k13, size, low, none, value, direct, le,
      Counts.low28, decide_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [linkSlot_eq], ?_, ?_⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [linkSlot_eq]; rfl
    · exact saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩
    all_goals simp [put_apply]
  · have low29 := Counts.low (n := code.length + 29) (by omega)
    have value := Counts.value (n := code.length + 29) (by omega)
    have direct := Counts.inline (n := code.length + 29) (by omega)
    have signed := Counts.signed (n := code.length) (by omega)
    x86_walk linked ex room [top, raw, k5, k12, k13, size, base, low, low29, none, value, direct,
      signed, Counts.unbias, Counts.biased, Counts.low28, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [linkSlot_eq], ?_, ?_⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [linkSlot_eq]; rfl
    · exact saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩
    all_goals simp [put_apply, BitVec.add_comm]

/-- The result byte of GetScriptOp is tested after sign extension. -/
theorem found_test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
    (BitVec.truncate 8 1#64))) == 0#64) = false := by decide

/-- A zero result byte ends the loop. -/
theorem ended_test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
    (BitVec.truncate 8 0#64))) == 0#64) = true := by decide

/-- After a token the count includes it if it is OP_CODESEPARATOR. -/
theorem countMore {op : UInt8} (h : Point sp fs m rs (counting g sp script cnt) 517#64 t)
    (env : Env p sp t.mem) (obj : Script p sp t.mem script data code) (small : cnt < 2 ^ 31)
    (yes : t.regs 0 = 1) (name : readLE t.mem (sp + 156#64) 4 = word op.toNat) :
    CheckedArrives p t (fun u =>
      Point sp fs m rs (counting g sp script (cnt + if op = 0xab then 1 else 0)) 484#64 u ∧
      u.mem = t.mem ∧ u.regs 0 = resize false (readLE t.mem (script + 28#64) 4)) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, df, change⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  obtain ⟨a28, -, -⟩ := script_reads obj
  dsimp only at *
  replace k3 : r 3 = word cnt := k3
  replace k5 : r 5 = sp + 156#64 := k5
  replace k12 : r 12 = sp + 168#64 := k12
  replace k13 : r 13 = script := k13
  have byte : op.toNat < 256 := op.toNat_lt
  have low := Counts.low (n := op.toNat) (by omega)
  have same : (word op.toNat == 171#64) = decide (op = 0xab) := by
    rw [show (171#64 : Word) = word 171 from rfl, Counts.same (by omega) (by decide)]
    exact decide_eq_decide.mpr ⟨fun eq => UInt8.toNat_inj.mp eq, fun eq => eq ▸ rfl⟩
  have c171 : BitVec.zeroExtend 64 (BitVec.truncate 32 171#64) = 171#64 := by decide
  by_cases sep : op = 0xab
  · replace same := same.trans (decide_eq_true sep)
    rw [ite_eq_left sep]
    x86_steps 3 linked ex room [top, yes, k3, k13, name, low, c171, same, found_test,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] 484
    refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, saved_all.mpr ⟨?_, k5, k12, k13, k14,
      k15⟩, rfl, df, change⟩, rfl, rfl⟩
    have one : word cnt + 1#64 = word (cnt + 1) := Counts.add cnt 1
    change BitVec.zeroExtend 64 (BitVec.truncate 32 (word cnt + 1#64)) = word (cnt + 1)
    rw [one, Counts.low (by omega)]
  · replace same := same.trans (decide_eq_false sep)
    rw [ite_eq_right sep]
    x86_steps 3 linked ex room [top, yes, k3, k13, name, low, c171, same, found_test,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] 484
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩,
      rfl, df, change⟩, rfl, rfl⟩

/-- The difference of two counts. -/
theorem word_sub {a b : Nat} (le : b ≤ a) : word a + -word b = word (a - b) := by
  rw [← BitVec.sub_eq_add_neg, ← Counts.span (word b) (a - b), Counts.add, Nat.add_sub_cancel' le]

/-- After the last token the script length less the count goes to the
CompactSize writer. The script and context registers are restored. -/
theorem countDone (h : Point sp fs m rs (counting g sp script cnt) 517#64 t)
    (env : Env p sp t.mem) (obj : Script p sp t.mem script data code) (le : cnt ≤ code.length)
    (no : t.regs 0 = 0) (body : g 3 = script) (hash : g 13 = ctx)
    (slot : readLE t.mem (sp + 56#64) 8 = ctx) :
    CheckedArrives p t (fun u =>
      Call .count sp fs (copying g sp) t.mem ctx 553#64 u ∧
        u.regs 6 = word (code.length - cnt)) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  obtain ⟨a28, -, form⟩ := script_reads obj
  have short := obj.small
  dsimp only at *
  replace k3 : r 3 = word cnt := k3
  replace k5 : r 5 = sp + 156#64 := k5
  replace k12 : r 12 = sp + 168#64 := k12
  replace k13 : r 13 = script := k13
  have lowc := Counts.low (n := cnt) (by omega)
  have low := Counts.low (n := code.length) (by omega)
  have rest := Counts.low (n := code.length - cnt) (by omega)
  have diff := word_sub le
  rcases form with ⟨size, small, -⟩ | ⟨size, -⟩
  · have value := Counts.value (n := code.length) (by omega)
    have direct := Counts.inline (n := code.length) (by omega)
    x86_walk linked ex room [top, no, slot, k3, k13, size, low, lowc, rest, diff, value, direct,
      small, ended_test, Counts.low28, decide_true, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [link_eq], by rw [link_eq]; rfl, rfl,
      saved_all.mpr ⟨body.symm, k5, k12, hash.symm, k14, k15⟩⟩, rfl⟩
  · have low29 := Counts.low (n := code.length + 29) (by omega)
    have value := Counts.value (n := code.length + 29) (by omega)
    have direct := Counts.inline (n := code.length + 29) (by omega)
    x86_walk linked ex room [top, no, slot, k3, k13, size, low, low29, lowc, rest, diff, value,
      direct, ended_test, Counts.low28, Counts.biased, Counts.unbias, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [link_eq], by rw [link_eq]; rfl, rfl,
      saved_all.mpr ⟨body.symm, k5, k12, hash.symm, k14, k15⟩⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
