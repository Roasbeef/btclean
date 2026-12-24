import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteMeasure

/-!
  # Skipping repeated copies of the signature

  Before it reads an opcode, the scan skips every back-to-back copy of
  the encoded signature at the cursor and counts each of them.

  Checked claims:
  * One pass skips the pattern exactly when it is a prefix of the remaining bytes.
  * The passes together leave the suffix given by dropRepeatedPrefix.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open KeyHash (deleteFrame DeleteLive pushObject codeCount patternCount patternUnbias
  patternCount_small patternData payloadDistinct)
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

open Scan (Framed)
open VerifySequenceFixture (executable)
open KeyHash (DeleteSaved codeData)
open BtcLean.Script (dropRepeatedPrefix)
open Spend (codeSlice codeSlice_length)
open VerifyWitness (away)
open scoped KeyHash

variable {r q : Nat → Word} {m : Memory} {size cursor len removed n : Nat}
  {script code pattern kept : List UInt8}
  {data : Word} {s t : State}

set_option maxHeartbeats 800000 in
-- Decode one store and the following width branch.
/-- A match moves the cursor by the pattern length and counts one deletion. -/
theorem consume
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Measured r q size cursor len removed n) (skip : q 10 = word n)
    (fit : cursor + n ≤ size) (bound : size ≤ 10000) (few : removed ≤ cursor)
    (limit : n ≤ 523) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 370, q, m⟩ (fun t =>
      t.pc = testPC n ∧ Measured r t.regs size (cursor + n) len (removed + 1) n ∧
      t.mem = store64 m (deleteFrame + 64) (codeAt size (cursor + n))) := by
  obtain ⟨⟨⟨⟨top, gp, tp, pattern, obj⟩, cur, found, cap, stop, op⟩, old⟩, nine, left, tag,
    inline, external⟩ := regs
  have small := patternCount_small limit
  have value : (word (patternCount n)).toNat = patternCount n := word_toNat (by omega)
  have rest : codeAt size size - codeAt size (cursor + n) = word (size - (cursor + n)) := by
    have := codeAt_sub size (cursor + n) (size - (cursor + n))
    rwa [Nat.add_sub_cancel' fit] at this
  have more : (word removed + 1 : Word) = word (removed + 1) := word_add removed 1
  rv_window mapped ex
  rw [cur, skip, ← codeAt_add, stop, rest]
  rv_stores mapped ex as saved with [top]
  rw [found, more, cap, tag, value, Tokenizer.extend_small (by omega : removed + 1 < 2 ^ 31),
    Tokenizer.extend_small (by omega : size - (cursor + n) < 2 ^ 31),
    show (28 : Word).toNat = 28 from rfl]
  refine ⟨_, .refl, ?_, ⟨⟨⟨⟨top, gp, tp, pattern, obj⟩, rfl, rfl, cap, stop, op⟩, old⟩, rfl, rfl,
    tag, inline, external⟩, rfl⟩
  dsimp only
  have discr : 28 < patternCount n ↔ ¬n ≤ 28 := by
    unfold patternCount
    split <;> omega
  simp only [decide_eq_true_eq, discr, testPC]
  split_ifs <;> rfl

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The scan during its comparisons at the given instruction. -/
structure Probe (site : Word) (script code pattern kept : List UInt8) (data : Word)
    (r : Nat → Word) (cursor removed : Nat) (s : State) : Prop where
  /-- Control is at the named instruction. -/
  pc : s.pc = site
  /-- Both arguments and the linked image are intact. -/
  inputs : Inputs script code pattern data s.mem
  /-- The caller's registers can be restored. -/
  saved : DeleteSaved r s.mem
  /-- The registers hold the cursor and both lengths. -/
  regs : Measured r s.regs code.length cursor kept.length removed pattern.length
  /-- The cursor is in memory. -/
  locals : Locals s.mem code.length cursor
  /-- The result object holds the bytes kept so far. -/
  result : Kept kept s.mem
  /-- The cursor is inside the script code. -/
  bound : cursor ≤ code.length
  /-- Every deletion moved the cursor. -/
  few : removed ≤ cursor

/-- The first comparison at a cursor begins with both lengths. -/
theorem View.probe (h : View script code pattern kept data r cursor removed s)
    (bound : cursor ≤ code.length) (few : removed ≤ cursor) :
    ∃ t, CheckedTrace permissions s t ∧
      Probe (testPC pattern.length) script code pattern kept data r cursor removed t ∧
      Reads s.mem t.mem := by
  have ex := executable .findAndDelete (by decide +kernel)
  obtain ⟨_, limit, count, _⟩ := h.inputs.count
  obtain ⟨t, path, site, regs, mem⟩ :=
    measure h.inputs.mapped ex h.regs h.locals count limit bound h.inputs.code.bound
  rw [← h.pc] at path
  exact ⟨t, path, ⟨site, mem ▸ h.inputs, mem ▸ h.saved, regs, mem ▸ h.locals, mem ▸ h.result,
    bound, few⟩, mem ▸ .refl⟩

omit supplied in
/-- A cursor write changes nothing else that the scan needs. -/
theorem moveCursor (saved : DeleteSaved r m) (locals : Locals m size cursor)
    (result : Kept kept m) :
    let heap := store64 m (deleteFrame + 64) (codeAt size n)
    Reads m heap ∧ DeleteSaved r heap ∧ Locals heap size n ∧ Kept kept heap := by
  have frame : Framed m (store64 m (deleteFrame + 64) (codeAt size n)) deleteFrame 104 :=
    Framed.write (by decide) fun _ _ _ => rfl
  have exact₁ : Framed m (store64 m (deleteFrame + 64) (codeAt size n)) (deleteFrame + 64) 8 :=
    fun _ _ gap => gap.read_store _ _
  have limit : kept.length ≤ 15000 := by
    by_cases small : kept.length ≤ 28
    · omega
    obtain ⟨_, _, _, _, _⟩ := result.external (by omega)
    omega
  have base := resultData_toNat kept.length
  have low : (deleteFrame + 64).toNat = 29904 := rfl
  refine ⟨.frame (KeyHash.localFrame frame), saved.after frame,
    ⟨(exact₁ _ _ (away (by decide))).trans locals.1, (exact₁ _ _ (away (by decide))).trans
      locals.2.1, readLE_store64 _ _ _⟩,
    ⟨(exact₁ _ _ (away (by decide))).trans result.count, fun large => ?_, ?_⟩⟩
  · obtain ⟨ptr, cap, covers, small, room⟩ := result.external large
    exact ⟨(exact₁ _ _ (away (by decide))).trans ptr, cap, covers, small,
      (exact₁ _ _ (away (by decide))).trans room⟩
  apply result.bytes.after
  intro i hi
  apply KeyHash.byte_of_read
  apply exact₁
  apply away
  have : (resultData kept.length + word i).toNat = (resultData kept.length).toNat + i := by
    rw [BitVec.toNat_add, word_toNat (by omega), Nat.mod_eq_of_lt]
    split at base <;> omega
  split at base <;> omega

omit supplied in
/-- Both lengths survive the byte loop. -/
theorem Measured.keep {a : Nat → Word} (h : Measured r q size cursor len removed n)
    (eq : ∀ j, j ∉ [12, 13, 14, 15] → a j = q j) : Measured r a size cursor len removed n := by
  simpa (disch := decide) only [Measured, Regs, Cursors, DeleteLive, eq] using h

/-- One comparison either skips the pattern or goes on to the opcode. -/
theorem Probe.step
    (h : Probe (testPC pattern.length) script code pattern kept data r cursor removed s) :
    ∃ t, CheckedTrace permissions s t ∧ Reads s.mem t.mem ∧
      (if pattern.isPrefixOf (code.drop cursor) then
        cursor + pattern.length ≤ code.length ∧ Probe (testPC pattern.length) script code pattern
          kept data r (cursor + pattern.length) (removed + 1) t
      else Probe (coreRV64FindAndDeleteBase + 282) script code pattern kept data r cursor
        removed t) := by
  have ex := executable .findAndDelete (by decide +kernel)
  obtain ⟨pos, limit, _, base, ptr⟩ := h.inputs.count
  have size := h.inputs.code.bound
  obtain ⟨u, path, branch, mem⟩ := compareLength h.inputs.mapped ex h.regs base ptr pos limit size
  rw [← h.pc] at path
  have stay : ∀ {v : State}, v.pc = coreRV64FindAndDeleteBase + 282 →
      Measured r v.regs code.length cursor kept.length removed pattern.length →
      v.mem = s.mem → Probe (coreRV64FindAndDeleteBase + 282) script code pattern kept data r
        cursor removed v :=
    fun pc regs same => ⟨pc, same ▸ h.inputs, same ▸ h.saved, regs, same ▸ h.locals,
      same ▸ h.result, h.bound, h.few⟩
  have whole : (code.drop cursor).length = code.length - cursor := List.length_drop
  by_cases fit : pattern.length ≤ code.length - cursor
  case neg =>
    rw [ite_eq_right fit] at branch
    have never : pattern.isPrefixOf (code.drop cursor) = false := by
      by_contra yes
      have := (List.isPrefixOf_iff_prefix.mp (Bool.not_eq_false _ ▸ yes)).length_le
      omega
    refine ⟨u, path, mem ▸ .refl, ?_⟩
    rw [never, ite_eq_right Bool.false_ne_true]
    exact stay branch.1 branch.2 mem
  rw [ite_eq_left fit] at branch
  obtain ⟨site, regs, ten, eleven, fourteen, fifteen⟩ := branch
  have le : cursor + pattern.length ≤ code.length := by have := h.bound; omega
  have inputs : Inputs script code pattern data u.mem := mem ▸ h.inputs
  have width := codeSlice_length le
  have place := codeAt_toNat size le
  have start := codeAt_toNat size h.bound
  have where₁ := codeData_toNat code.length
  have where₂ : data.toNat = if pattern.length ≤ 28 then 30152 else 0x4600000 := by
    rw [base]
    unfold patternData
    split <;> decide
  have where₃ : (data + word pattern.length).toNat = data.toNat + pattern.length := by
    rw [BitVec.toNat_add, word_toNat (by omega), Nat.mod_eq_of_lt]
    split at where₂ <;> omega
  have first : Core.ScriptRange u.mem (u.regs 15) (u.regs 11) pattern := by
    rw [fifteen, eleven]
    exact inputs.push
  have second : Core.ScriptRange u.mem (u.regs 14) (codeAt code.length (cursor + pattern.length))
      (codeSlice code cursor pattern.length) := by
    rw [fourteen]
    refine ⟨by omega, by omega, fun i hi => ?_⟩
    rw [width] at hi
    rw [← codeAt_add]
    refine (inputs.code.bytes.contents (cursor + i) (by omega)).trans ?_
    simp only [codeSlice, List.getElem_take, List.getElem_drop]
  have open₁ : Legible (u.regs 15) (u.regs 11) := by
    rw [fifteen, eleven]
    intro x lo hi
    simp only [permissions]
    split at where₂ <;> omega
  have open₂ : Legible (u.regs 14) (codeAt code.length (cursor + pattern.length)) := by
    rw [fourteen]
    intro x lo hi
    simp only [permissions]
    split at where₁ <;> omega
  obtain ⟨v, compare, reached, same, keep⟩ := compareBytes inputs.mapped ex first second open₁
    open₂ width.symm (List.length_pos_iff.mp pos)
  rw [← site] at compare
  have regs₁ := regs.keep keep
  have equal : pattern.isPrefixOf (code.drop cursor) = true ↔
      pattern = codeSlice code cursor pattern.length := by
    rw [List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take, codeSlice]
  by_cases hit : pattern = codeSlice code cursor pattern.length
  case neg =>
    rw [ite_eq_right hit] at reached
    refine ⟨v, path.trans compare, (same.trans mem) ▸ .refl, ?_⟩
    rw [ite_eq_right (equal.not.mpr hit)]
    exact stay reached regs₁ (same.trans mem)
  rw [ite_eq_left hit] at reached
  have inputs₁ : Inputs script code pattern data v.mem := same ▸ inputs
  obtain ⟨t, onward, done, regs₂, heap⟩ := consume inputs₁.mapped ex regs₁
    ((keep 10 (by decide)).trans ten) le size h.few limit
  rw [← reached] at onward
  obtain ⟨reads, saved, locals, result⟩ :=
    moveCursor (n := cursor + pattern.length) h.saved h.locals h.result
  rw [same, mem] at heap
  rw [← heap] at reads saved locals result
  refine ⟨t, path.trans (compare.trans onward), reads, ?_⟩
  rw [ite_eq_left (equal.mpr hit)]
  exact ⟨le, done, h.inputs.after reads, saved, regs₂, locals, result, le, by
    have := h.few
    omega⟩

/-- The comparisons leave the suffix after all repeated copies. -/
theorem Probe.settle
    (h : Probe (testPC pattern.length) script code pattern kept data r cursor removed s) :
    ∃ t next count, CheckedTrace permissions s t ∧ Reads s.mem t.mem ∧
      code.drop next = dropRepeatedPrefix pattern (code.drop cursor) ∧ cursor ≤ next ∧
      (count = 0 → next = cursor) ∧
      Probe (coreRV64FindAndDeleteBase + 282) script code pattern kept data r next
        (removed + count) t := by
  induction k : code.length - cursor using Nat.strongRecOn generalizing cursor removed s with
  | _ k ih =>
    obtain ⟨t, path, same, branch⟩ := h.step
    have pos := h.inputs.count.1
    by_cases hit : pattern.isPrefixOf (code.drop cursor) = true
    · rw [ite_eq_left hit] at branch
      obtain ⟨le, next⟩ := branch
      obtain ⟨u, last, count, more, reads, suffix, far, _, done⟩ :=
        ih (code.length - (cursor + pattern.length)) (by omega) next rfl
      refine ⟨u, last, count + 1, path.trans more, same.trans reads, ?_, by omega,
        fun zero => by omega, by rwa [Nat.add_right_comm, Nat.add_assoc] at done⟩
      rw [suffix]
      conv_rhs => rw [dropRepeatedPrefix, dite_eq_left ⟨List.length_pos_iff.mp pos, hit⟩,
        List.drop_drop]
    rw [ite_eq_right hit] at branch
    refine ⟨t, cursor, 0, path, same, ?_, Nat.le_refl _, fun _ => rfl, branch⟩
    rw [dropRepeatedPrefix, dite_eq_right (fun both => hit both.2)]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
