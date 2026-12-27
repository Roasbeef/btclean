import BtcLean.Impl.ISA.RV64.CoreProgramDigest
import BtcLean.Impl.ISA.RV64.CoreProgramRun

/-!
  # VerifyWitnessProgram for a script hash on RV64

  For a program of 32 bytes the last witness item is the script. Core
  compares its hash with the program and runs it on the other items.

  Checked claims:
  * An empty witness is an error, and so is a script with another hash.
  * The return value and the status are those of the reference rule.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (ItemsFit itemsRule scriptRule)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (ScriptError)
open CoreEval (EvalRuns)
open CoreScriptHash (VerifySite headRegs)
open CoreSpend hiding Linked

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {vec src q : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k n cost cap : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {code : List UInt8} {items : List (List UInt8)}
  {result : Except ScriptError (List (List UInt8))}

/-- The last row is the first item. -/
private theorem last_item (count : rows.length = n + 1) (last : n < rows.length) :
    stackItems rows = rows[n].bytes :: stackItems (rows.take n) := by
  have split : rows = rows.take n ++ [rows[n]] := by
    rw [List.take_append_getElem, List.take_of_length_le (by omega)]
  refine (congrArg stackItems split).trans ?_
  rw [stackItems, List.map_append, List.reverse_append]
  rfl

/-- The script runs on the other items. -/
private theorem runScript (world : ProgramSetting p H lib S base start C)
    (runs : ItemsFit items →
      EvalRuns p H lib S base C.cell C.flags C.checker 1 code items cost result)
    (small : code.length ≤ 4000000) (input : RowsInput H p.readable S base src rows)
    (same : stackItems rows = items)
    (site : VerifySite (C.main src (rows.length + 1)) (programEntry + 844) u)
    (script : HeapScript u.mem (C.sp + 152#64) q cap code)
    (h : FrameState H S base start programShape C.sp C.rest mine (k + cost + stackUnits rows)
      u.mem C.cells (scriptBlocks q cap))
    (next : ∀ v, ProgramDone p H S base start C mine k (spendValue (itemsRule items result))
      (spendStatus (itemsRule items result)) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have checker : readLE u.mem (C.sp + 8#64) 8 = C.checker := h.cells _ List.mem_cons_self
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, args, regs, same'⟩ := scriptCall linked fixed.room regs checker
  rw [← same'] at h script
  refine .code path (runWitness world runs input same small (by decide) script h args regs
    (fun v mem => mainOwn (n := 0) v (List.mem_append_left _ mem)) (groundRegs regs).1
    fun v site value code script h => ?_)
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨⟨pcW, r', m'⟩, path, pcT, regsT, memT⟩ := programBack (r := r) linked
  dsimp only at *
  subst regsT memT
  exact .code path (programReturn world pcT (headRegs regs) value script (by omega) h code next)

/-- For a program of 32 bytes the function has the result of the reference
rule. -/
theorem programScriptHash (world : ProgramSetting p H lib S base u.mem C)
    (cover : lib.Covers (CoreSha.library p)) (cover' : lib.Covers (compareLibrary p))
    (size : C.hash.length = 32)
    (runs : ∀ code rest, items = code :: rest → Sha256.sha256 code = C.hash →
      ItemsFit rest → EvalRuns p H lib S base C.cell C.flags C.checker 1 code rest cost result)
    (input : WitnessInput p H S base vec src rows) (same : stackItems rows = items)
    (entry : ProgramEntry p H S base C vec mine (k + cost + stackUnits rows) u)
    (next : ∀ v, ProgramDone p H S base u.mem C mine k
      (spendValue (scriptRule C.hash items result))
      (spendStatus (scriptRule C.hash items result)) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have few := input.items.few
  refine programStart world cover input entry fun v site script h => ?_
  rw [ite_eq_left size] at site
  have linked := world.linked.work fixed.ses h.work
  generalize u.mem = start at *
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, rest⟩ := anyItem linked regs few world.errSome world.stored
  refine .code path ?_
  obtain none | ⟨n, count⟩ : rows.length = 0 ∨ ∃ n, rows.length = n + 1 := by
    cases h : rows.length with
    | zero => exact .inl rfl
    | succ n => exact .inr ⟨n, rfl⟩
  · rw [ite_eq_left none] at rest
    obtain ⟨pcT, regsT, memT⟩ := rest
    obtain rfl := List.length_eq_zero_iff.mp none
    obtain rfl : items = [] := same.symm
    exact programSet world ⟨pcT, regsT⟩ memT (by decide)
      (h.fewer.fewer (j := cost)) next
  · rw [ite_eq_right (by omega)] at rest
    obtain ⟨pcT, regsT, memT⟩ := rest
    have last : n < rows.length := by omega
    have length : (rows.take n).length = n := by
      rw [List.length_take]
      omega
    have items_ := last_item count last
    rw [same] at items_
    rw [items_, scriptRule] at next
    rw [← memT] at h
    have h := (Nat.exists_eq_add_of_le (stackUnits_item last)).elim fun spare eq =>
      FrameState.fewer (k := k + cost + (stackUnits (rows.take n) + units rows[n].bytes.length))
        (j := spare) (by rwa [Nat.add_assoc, ← eq])
    rw [← Nat.add_assoc] at h
    rw [← memT] at script
    have small := (input.items.now h.work last).small
    refine programCopy world input.items last count ⟨pcT, regsT⟩ script h fun v q cap site temp h =>
      programDigest world cover cover' size site temp small h fun v d site answer script h => ?_
    have linked := world.linked.work fixed.ses h.work
    obtain ⟨field, bound⟩ := fieldAt script small
    obtain ⟨pcU, r, m⟩ := v
    obtain ⟨pc, regs⟩ := site
    dsimp only at *
    subst pc
    obtain ⟨t, path, rest⟩ := digestTest linked fixed.room regs world.errSome world.stored field
      bound
    refine .code path ?_
    by_cases match_ : Sha256.sha256 rows[n].bytes = C.hash
    · rw [ite_eq_left (answer.mpr match_)] at rest
      obtain ⟨pcT, regsT, memT⟩ := rest
      rw [ite_eq_left match_] at next
      exact runScript world (runs _ _ items_ match_) small (input.items.take n) rfl
        ⟨pcT, by rw [length, ← count]; exact regsT⟩ (memT ▸ script)
        (by rw [memT]; exact h) next
    · rw [ite_eq_right (mt answer.mp match_)] at rest
      obtain ⟨pcT, regsT, sizeT, memT⟩ := rest
      rw [ite_eq_right match_] at next
      exact programMismatch world ⟨pcT, regsT⟩ sizeT memT script
        (h.fewer.fewer (j := cost)) next

end BtcLean.Impl.ISA.RV64.CoreWitness
