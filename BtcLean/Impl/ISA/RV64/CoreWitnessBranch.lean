import BtcLean.Impl.ISA.RV64.CoreWitnessRun
import BtcLean.Impl.ISA.Spend.WitnessVersions

/-!
  # The witness branch of VerifyScript on RV64

  After the two scripts have run and the top element is true, VerifyScript
  looks for a witness program in the locking script. This file follows the
  function from there to its return if it finds one.

  Checked claims:
  * An unlocking script that is not empty is an error with its own status.
  * Otherwise the function returns the result of VerifyWitnessProgram.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (SpendError)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out out' new : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k l need cap cap' version : Nat}
  {row row' : StackRow} {rows rows' : List StackRow} {program : List UInt8}
  {verdict : Except SpendError Unit} {u : State} {post : State → Prop}

/-- The exits need some of the variables. -/
theorem used_leave : ∀ v ∈ programCells R new l, v ∈ usedCells R version new l := by
  intro v mem
  simp only [programCells, usedCells, foundCells, mainCells, List.mem_cons] at mem ⊢
  tauto

/-- The stack is cut to one element after success. -/
private theorem cutAfter (fixed : VerifyFixed p H lib S base start R)
    (code : CoreWitness.Linked p base)
    (h : VerifyStage H S base start R mine k u.mem (usedCells R version new l) out cap [row, row']
      out' cap' rows' [(new, l)])
    (site : VerifySite R.ruled (verifyEntry + 1214) u) (value : u.regs 10 = 1)
    (next : ∀ v, VerifySite R.ruled (verifyEntry + 878) v →
      VerifyStage H S base start R mine k v.mem (usedCells R version new l) out cap [row] out' cap'
        rows' [(new, l)] → Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  have h1 := (h.forget (news := foundCells R version new l) fun v mem =>
    List.mem_cons_of_mem _ mem).put fixed 16#64 8 (fun m a => X86.StackReads.eight ..) (w := 1)
    (by decide) (by decide) (by
      rw [found_slots]
      decide)
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1214 := site.pc
  dsimp only at *
  obtain ⟨c, path, pc, link, regs, a0, a1, same⟩ := witnessPassed
    (fixed.linked.work fixed.ses h.work) room site.regs value
  rw [← same] at h1
  refine .code path (cutStack (init := [row]) (row := row') fixed code h1 usedBelow (by simp) pc
    link (ruledAll regs).1 (by decide) a0 a1 fun v siteV h2 => ?_)
  have regsV := backRegs regs siteV ruledOwn
  obtain ⟨pcU, g, m2⟩ := v
  obtain rfl : pcU = verifyEntry + 1112 := siteV.pc
  dsimp only at *
  obtain ⟨w, path2, pcW, regsW, same⟩ := resizeReturn (fixed.linked.work fixed.ses h2.work) room
    regsV (h2.cells (8#64, 8, 1) (by simp [foundCells, mainCells]))
  exact .code path2 (next w ⟨pcW, regsW⟩ (same.symm ▸ h2))

/-- The variables that the test for a script hash and the exit need. -/
private def lastCells (R : VerifyCall) (new : Word) (l : Nat) : List (Word × Nat × Word) :=
  (16#64, 8, 1) :: programCells R new l

/-- Their slots. -/
private theorem last_slots :
    cellSlots (lastCells R new l) = (16#64, 8) :: cellSlots (programCells R new l) := rfl

/-- The function returns with success after the test for a script hash. -/
private theorem acceptProgram (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (usedCells R version new l) out cap rows out'
      cap' rows' [(new, l)])
    (site : VerifySite R.ruled (verifyEntry + 878) u) (some : new ≠ 0) (small : l ≤ 40)
    (hash : Script.isPayToScriptHash R.lockCode = false) (on : witnessFlag R.flags ≠ 0)
    (clean : R.flags &&& 256#64 = 0)
    (next : ∀ v, VerifyDone p H S base start R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  refine askHash fixed (h.forget (news := lastCells R new l) (List.forall_mem_cons.mpr
    ⟨by simp [usedCells], used_leave⟩)) (by
      unfold Above
      rw [last_slots, program_slots, cells_slots]
      decide) (by
      rw [last_slots, program_slots, cells_slots]
      decide) site fun w siteW value h1 => ?_
  rw [hash, ite_eq_right Bool.false_ne_true] at value
  obtain ⟨pcU, r, m⟩ := w
  obtain rfl : pcU = verifyEntry + 888 := siteW.pc
  dsimp only at *
  obtain ⟨x, path, pc, regs, same⟩ := hashMiss (fixed.linked.work fixed.ses h1.work)
    (fixed.frame.room fixed.ses) siteW.regs value clean on
    (h1.cells (16#64, 8, 1) List.mem_cons_self)
  exact .code path (leaveProgramAccept fixed
    (same.symm ▸ h1.forget fun v mem => List.mem_cons_of_mem _ mem) some (by omega) ⟨pc, regs⟩
    next)

/-- From the first test after the two scripts to the return, for a locking
script that is a witness program. Two elements are on the stack: the version
and the program. -/
theorem afterWitness (fixed : VerifyFixed p H lib S base start R)
    (code : CoreWitness.Linked p base) (plain : R.flags &&& 64#64 = 0)
    (clean : R.flags &&& 256#64 = 0) (on : witnessFlag R.flags ≠ 0)
    (some : Script.witnessProgram? R.lockCode = some (version, program))
    (runs : R.sigCode = [] →
      CoreWitness.ProgramRuns p H lib S base R.cell version false program R.flags R.checker
        R.witness need verdict)
    (h : VerifyStage H S base start R mine (k + need + 1) u.mem (mainCells R) out cap rows out' cap'
      rows' [])
    (two : R.sigCode = [] → ∃ a b, rows = [a, b])
    (site : VerifySite R.tested (verifyEntry + 646) u)
    (next : ∀ v, (if R.sigCode = [] then
        VerifyDone p H S base start R mine k (spendValue verdict) (spendStatus verdict) v
      else VerifyDone p H S base start R mine k 0 40 v) → Served p lib post v) :
    Served p lib post u := by
  have small : program.length ≤ 40 := by
    obtain ⟨op, size, shape, -, le, -⟩ := program_parts some
    rw [shape] at le
    simp only [List.length_cons] at le
    omega
  have few : version < 2 ^ 31 := by
    have := Spend.witnessVersion_le some
    omega
  refine foundProgram fixed h site on some fun v new siteV value nonzero bytes h1 => ?_
  refine testUnlock fixed h1 siteV value fun w siteW keep h2 => ?_
  have bytes2 : ShaReply.argument w.mem new (word program.length) = program := by
    have value : (word program.length).toNat = program.length := X86.Counts.value (by omega)
    have mem : (new, program.length) ∈ verifyBlocks out cap rows out' cap' rows'
        [(new, program.length)] :=
      List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
    refine ((Heap.Keeps.changes keep fun r own => h1.work.owned ⟨S, List.mem_cons_self,
      (R.slots (by decide) r own).trans fixed.frame.inside⟩).argument ?_ ?_).trans bytes
    · rw [value]
      exact Heap.block_owned (h1.work.live _ (List.mem_append_left _ mem))
    · rw [value]
      exact Clear.apart (r := (new, program.length)) fun r own =>
        h1.away ((R.slots (by decide) r own).trans fixed.frame.inside) _ mem
  by_cases empty : R.sigCode = []
  · rw [ite_eq_left (by rw [empty]; rfl)] at siteW
    simp only [empty, ↓reduceIte] at next
    refine runProgram fixed code plain (runs empty) few h2 small bytes2 siteW
      fun x _ told siteX valueX status h3 => ?_
    cases verdict with
    | error e =>
      exact leaveProgramFailed fixed (h3.forget used_leave) nonzero (by omega) siteX valueX
        (status.trans (told e rfl)) next
    | ok a =>
      obtain ⟨row, row', rfl⟩ := two empty
      refine cutAfter fixed code h3 siteX valueX fun y siteY h4 => ?_
      exact acceptProgram fixed h4 siteY nonzero small (program_notHash some) on clean next
  · rw [ite_eq_right (by simpa using empty)] at siteW
    simp only [empty, ↓reduceIte] at next
    exact leaveMalleated fixed ((h2.fewer (j := need)).forget used_leave) nonzero (by omega) siteW
      next

end BtcLean.Impl.ISA.RV64.CoreScriptHash
