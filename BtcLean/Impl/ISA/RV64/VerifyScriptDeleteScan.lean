import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteRead

/-!
  # The complete FindAndDelete scan

  Each pass appends the last opcode, skips repeated signatures and reads
  the next opcode. The scan ends when the reader fails, either at the
  end of the script code or at a truncated push.

  Checked claims:
  * The scan terminates for every script code within the interpreter's limit.
  * The result and the unread suffix together equal findAndDeleteFrom.
  * If nothing was deleted, the result is a prefix of the script code.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access executable)
open Tokenizer (word)
open KeyHash (deleteFrame DeleteLive DeleteSaved codeCount)
open BtcLean.Script (Token findAndDeleteFrom dropRepeatedPrefix)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {size cursor next idx n len removed : Nat}
  {script code pattern kept : List UInt8} {data : Word} {s t : State}

/-- The deletion copies a suffix that does not parse. -/
theorem deleteFrom_none {bytes tail : List UInt8}
    (skip : dropRepeatedPrefix pattern bytes = tail) (parse : Scan.read tail = none) :
    findAndDeleteFrom pattern bytes = tail := by
  rw [findAndDeleteFrom]
  split
  · rename_i empty
    exact empty.symm.trans skip
  rename_i op rest found
  obtain rfl := found.symm.trans skip
  change Token.read op rest = none at parse
  split
  · rfl
  rename_i again
  rw [parse] at again
  cases again

/-- The deletion copies one parsed token and continues after it. -/
theorem deleteFrom_some {bytes tail rest : List UInt8} {token : Token}
    (skip : dropRepeatedPrefix pattern bytes = tail)
    (parse : Scan.read tail = some (token, rest)) :
    rest = tail.drop token.byteSize ∧ token.byteSize ≤ tail.length ∧ 0 < token.byteSize ∧
      findAndDeleteFrom pattern bytes =
        tail.take token.byteSize ++ findAndDeleteFrom pattern rest := by
  cases tail with
  | nil => cases parse
  | cons op bytes₁ =>
    change Token.read op bytes₁ = some (token, rest) at parse
    obtain ⟨_, _, suffix, count⟩ := Token.read_consumes parse
    refine ⟨suffix, by omega, by unfold Token.byteSize; omega, ?_⟩
    rw [findAndDeleteFrom]
    split
    · rename_i empty
      cases empty.symm.trans skip
    rename_i found
    cases found.symm.trans skip
    split
    · rename_i again
      rw [parse] at again
      cases again
    rename_i again
    rw [parse] at again
    cases again
    rw [show (op :: bytes₁).length - rest.length = token.byteSize by omega]

/-- A successful read reloads the cursor and selects the next append. -/
theorem resumeScan
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Regs r q size cursor len removed) (success : q 10 = 1)
    (moved : readLE m (deleteFrame + 64) 8 = codeAt size next) (bound : len ≤ 15000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 308, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + (if len ≤ 28 then 114 else 316) ∧
      Regs r t.regs size cursor len removed ∧ t.regs 27 = codeAt size next ∧ t.mem = m) := by
  obtain ⟨⟨⟨top, gp, tp, pattern, obj⟩, cur, found, cap, stop, op⟩, old⟩ := regs
  have total : codeCount len < 2 ^ 64 := by
    unfold codeCount
    split <;> omega
  rv_window mapped ex
  rw [success, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [top, moved, cap, old, word_toNat total, show (28 : Word).toNat = 28 from rfl]
  refine ⟨access (by decide), _, .refl, ?_,
    ⟨⟨⟨top, gp, tp, pattern, obj⟩, cur, found, cap, stop, op⟩, old⟩, rfl, rfl⟩
  dsimp only
  have discr : codeCount len ≤ 28 ↔ len ≤ 28 := by
    unfold codeCount
    split <;> omega
  simp only [decide_eq_true_eq, discr]
  split <;> rfl

/-- A failed read leaves the loop. -/
theorem stopScan
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (failed : q 10 = 0) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 308, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 536 ∧ t.regs = q ∧ t.mem = m) := by
  rv_window mapped ex
  rw [failed, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The scan after its loop. The unread suffix is still to be appended. -/
structure Scanned (script code pattern kept : List UInt8) (data : Word) (r : Nat → Word)
    (cursor removed : Nat) (s : State) : Prop where
  /-- Control is at the test of the number of deletions. -/
  pc : s.pc = coreRV64FindAndDeleteBase + 536
  /-- Both arguments and the linked image are intact. -/
  inputs : Inputs script code pattern data s.mem
  /-- The caller's registers can be restored. -/
  saved : DeleteSaved r s.mem
  /-- The registers hold the start of the unread suffix. -/
  regs : Regs r s.regs code.length cursor kept.length removed
  /-- The registers hold the length of the unread suffix. -/
  rest : s.regs 9 = word (code.length - cursor) ∧ s.regs 18 = word (code.length - cursor)
  /-- The result object holds the bytes kept so far. -/
  result : Kept kept s.mem
  /-- The unread suffix starts inside the script code. -/
  bound : cursor ≤ code.length
  /-- The result is no longer than the bytes already read. -/
  short : kept.length ≤ cursor
  /-- Every deletion moved the cursor. -/
  few : removed ≤ cursor
  /-- Without a deletion the result is what has been read. -/
  plain : removed = 0 → kept = code.take cursor

/-- One read decides between the end of the scan and a further append. -/
theorem ReadBack.branch (h : ReadBack script code pattern kept data r cursor removed s)
    (short : kept.length ≤ cursor) (plain : removed = 0 → kept = code.take cursor) :
    ∃ t, CheckedTrace permissions s t ∧ t.mem = s.mem ∧
      match Scan.read (code.drop cursor) with
      | none => Scanned script code pattern kept data r cursor removed t
      | some (token, _) =>
        Loop script code pattern kept data r cursor (cursor + token.byteSize) removed t := by
  have ex := executable .findAndDelete (by decide +kernel)
  have limit := h.inputs.code.bound
  have inside := h.bound
  have res := h.outcome
  unfold Core.ReadResult at res
  cases parse : Scan.read (code.drop cursor) with
  | none =>
    rw [parse] at res
    obtain ⟨t, path, done, regs, mem⟩ := stopScan h.inputs.mapped ex res.1
    rw [← h.pc] at path
    exact ⟨t, path, mem, done, mem ▸ h.inputs, mem ▸ h.saved, regs ▸ h.regs, regs ▸ h.rest,
      mem ▸ h.result, h.bound, short, h.few, plain⟩
  | some found =>
    obtain ⟨token, rest⟩ := found
    rw [parse] at res
    obtain ⟨success, _, moved⟩ := res
    rw [← codeAt_add] at moved
    obtain ⟨t, path, done, regs, next, mem⟩ :=
      resumeScan h.inputs.mapped ex h.regs success moved (by omega)
    rw [← h.pc] at path
    exact ⟨t, path, mem, done, mem ▸ h.inputs, mem ▸ h.saved, regs, next,
      mem ▸ ⟨h.spilled.1, h.spilled.2, moved⟩, mem ▸ h.result⟩

/-- The scan ends with a split of the exact deletion result. -/
theorem Loop.scan (h : Loop script code pattern kept data r idx (idx + n) removed s)
    (bound : idx + n ≤ code.length) (short : kept.length ≤ idx) (few : removed ≤ idx)
    (plain : removed = 0 → kept = code.take idx) :
    ∃ t final last count, Steps s t ∧ Reads s.mem t.mem ∧
      Scanned script code pattern final data r last count t ∧
      final ++ code.drop last =
        kept ++ codeSlice code idx n ++ findAndDeleteFrom pattern (code.drop (idx + n)) := by
  induction k : code.length - (idx + n) using Nat.strongRecOn
    generalizing kept idx n removed s with
  | _ k ih =>
    have limit := h.inputs.code.bound
    obtain ⟨a, append, view, reads₁⟩ := h.append bound (by omega)
    have width := codeSlice_length bound
    obtain ⟨b, first, probe, reads₂⟩ := view.probe bound (by omega)
    obtain ⟨c, next, count, skip, reads₃, suffix, far, still, settled⟩ := probe.settle
    obtain ⟨d, read, reads₄, back⟩ := settled.read
    have size : (kept ++ codeSlice code idx n).length = kept.length + n := by
      rw [List.length_append, width]
    have plain₁ : removed + count = 0 → kept ++ codeSlice code idx n = code.take next := by
      intro zero
      rw [plain (by omega), still (by omega), codeSlice, List.take_add]
    obtain ⟨t, last, mem, branch⟩ := back.branch (by omega) plain₁
    have path : Steps s t := append.append (first.trans (skip.trans (read.trans last)))
    have reads : Reads s.mem t.mem :=
      mem ▸ ((reads₁.trans reads₂).trans reads₃).trans reads₄
    cases parse : Scan.read (code.drop next) with
    | none =>
      rw [parse] at branch
      refine ⟨t, _, next, _, path, reads, branch, ?_⟩
      rw [deleteFrom_none suffix.symm parse]
    | some found =>
      obtain ⟨token, rest⟩ := found
      rw [parse] at branch
      obtain ⟨after, fits, pos, split⟩ := deleteFrom_some suffix.symm parse
      rw [List.length_drop] at fits
      have within := settled.bound
      have more := settled.few
      obtain ⟨u, final, last, total, steps, reads₅, done, joined⟩ :=
        ih (code.length - (next + token.byteSize)) (by omega) branch (by omega) (by omega) more
          plain₁ rfl
      refine ⟨u, final, last, total, path.trans steps, reads.trans reads₅, done, ?_⟩
      rw [joined, split, after, List.drop_drop, codeSlice, codeSlice]
      simp only [List.append_assoc]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
