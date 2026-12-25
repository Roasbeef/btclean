import BtcLean.Impl.ISA.X86.WitnessRun

/-!
  # The witness branch of VerifyScript on x86-64

  After the two scripts have run and the top element is true, VerifyScript
  looks for a witness program in the locking script. This file follows the
  function from there to its return if it finds one of version 0.

  Checked claims:
  * An unlocking script that is not empty is an error with its own status.
  * Otherwise the function returns the result of VerifyWitnessProgram.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open BtcLean.Script (SpendError)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs out out' new : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k l need cap cap' version : Nat}
  {row row' : StackRow} {rows rows' : List StackRow} {program : List UInt8}
  {verdict : Except SpendError Unit} {u : State} {post : State → Prop}

/-- The exits need some of the variables. -/
theorem used_leave {had : Word} :
    ∀ v ∈ programCells R new l, v ∈ usedCells R had version new l := by
  intro v mem
  simp only [programCells, usedCells, foundCells, mainCells, VerifyCall.cells, List.mem_cons,
    List.mem_append] at mem ⊢
  tauto

/-- The stack is cut to one element after success. -/
private theorem cutAfter (fixed : VerifyFixed p H lib S base start fs R)
    (code : Witness.Linked p base)
    (h : VerifyStage H S base start R mine k u.mem (usedCells R 1 0 new l) out cap [row, row'] out'
      cap' rows' [(new, l)])
    (site : RunSite fs R (verifyEntry + 2020) u)
    (next : ∀ v, RunSite fs R (verifyEntry + 1465) v →
      VerifyStage H S base start R mine k v.mem (usedCells R 1 0 new l) out cap [row] out' cap'
        rows' [(new, l)] → Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, top, frame, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, c, path, call, c7, c6⟩ := resizeCall (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room top frame
    (h.cells (48#64, 8, R.sp + 112#64)
      (by simp [usedCells, foundCells, mainCells, VerifyCall.cells]))
  refine .code path (cutStack (init := [row]) (row := row') fixed code h usedBelow call
    (path.direction.trans df) (by decide) c7 c6 fun v site h2 => ?_)
  obtain ⟨pcV, r4V, keptV, tlsV, dfV⟩ := site
  rw [calleeSaved_all] at keptV
  obtain ⟨v3, v5, v12, v13, v14, v15⟩ := keptV
  obtain ⟨pcW, g2, f2, m2, fs2⟩ := v
  dsimp only at *
  subst pcV tlsV
  obtain ⟨-, w, path2, pcW, tlsW, ⟨w4, w5, w15⟩, w12, same⟩ := resizeReturn (f := f2) (r := g2)
    (fs := fs2) (fixed.linked.work fixed.ses h2.work) room (v5.trans frame)
    (h2.cells (24#64, 4, 1) (by simp [usedCells, foundCells, mainCells]))
  exact .code path2 (next w ⟨⟨pcW, tlsW, path2.direction.trans dfV, w4.trans r4V,
    w5.trans (v5.trans frame), w15.trans (v15.trans r15)⟩, lowByte_eq (w12.trans v12) r12⟩
    (same.symm ▸ h2))

/-- A witness program is not a script hash. -/
theorem program_notHash {code : List UInt8}
    (some : Script.witnessProgram? code = some (version, program)) :
    Script.isPayToScriptHash code = false := by
  obtain ⟨op, size, rfl, -, -, kind, -⟩ := program_parts some
  by_contra yes
  rw [Bool.not_eq_false] at yes
  simp only [Script.isPayToScriptHash, List.getElem?_cons_zero, Bool.and_eq_true, beq_iff_eq,
    Option.some.injEq] at yes
  obtain rfl : op = 0xa9 := by tauto
  revert kind
  unfold IsVersion
  decide

/-- The function returns with success after the test for a script hash. -/
private theorem acceptProgram (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (usedCells R 1 0 new l) out cap [row] out' cap'
      rows' [(new, l)])
    (site : RunSite fs R (verifyEntry + 1465) u) (some : new ≠ 0) (small : l ≤ 40)
    (hash : Script.isPayToScriptHash R.lockCode = false) (on : witnessFlag R.flags ≠ 0)
    (clean : R.flags &&& 256#64 = 0)
    (next : ∀ v, VerifyDone p H S base start fs R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  have cell {v : Word × Nat × Word} (mem : v ∈ mainCells R) :
      v ∈ usedCells R 1 0 new l := by simp [usedCells, foundCells, mem]
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, top, frame, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, c, path, call, c7⟩ := hashCall (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room top frame
    (h.cells (56#64, 8, R.lock) (cell (by simp [mainCells])))
  have rest := h.forget (news := (8#64, 1, 1) :: (108#64, 4, word 0) :: (176#64, 8, new) ::
    (184#64, 8, new + word l) :: (192#64, 8, new + word l) ::
      (32#64, 4, witnessFlag R.flags) :: mainCells R) (by
        intro v mem
        simp only [usedCells, foundCells, List.mem_cons] at mem ⊢
        tauto)
  have h2 := (rest.put fixed 16#64 8 (fun m a => StackReads.eight ..) (w := R.sp + 176#64)
    (by decide) (by decide) (by
      have slots : cellSlots ((8#64, 1, 1) :: (108#64, 4, word 0) :: (176#64, 8, new) ::
        (184#64, 8, new + word l) :: (192#64, 8, new + word l) ::
          (32#64, 4, witnessFlag R.flags) :: mainCells R) = (8#64, 1) :: (108#64, 4) ::
            (176#64, 8) :: (184#64, 8) :: (192#64, 8) :: (32#64, 4) :: (24#64, 4) :: (56#64, 8) ::
              cellSlots R.cells := rfl
      rw [slots, cells_slots]
      decide)).forget (news := usedCells R 1 0 new l) (by
        intro v mem
        simp only [usedCells, foundCells, List.mem_cons] at mem ⊢
        tauto)
  have h3 := h2.link fixed usedBelow.1 call
  obtain ⟨room', top', link, away, canary, full, slot⟩ := h3.leafReady fixed call rfl
    (o := 18446744073709551584#64) (n := 32) (by decide) (by decide) (by decide) (by decide)
  have ranges : R.range ∈ R.ranges := by simp [VerifyCall.ranges]
  obtain ⟨news, trail, -⟩ := h3.trail
  have objApart := (fixed.lock.objectClear _ ranges).mono slot
  have clear := (fixed.lock.clear _ ranges).mono slot
  have own := fixed.lock.now trail
  have kept' := call.kept
  have dfC := path.direction.trans df
  obtain ⟨pcC, rC, fC, mC, fsC⟩ := c
  obtain ⟨pcE, tlsC, -, -, -⟩ := call
  dsimp only at *
  subst pcE tlsC
  obtain ⟨-, w, path2, pcW, tlsW, topW, keptW, valueW, keepW⟩ := hashTest (f := fC)
    (fixed.linked.work fixed.ses h3.work) room' top' c7 fixed.ses.tls away canary link
    (by decide) own objApart clear
  have h4 := h3.leaf fixed usedBelow.1 (by decide) (by decide) keepW
  rw [calleeSaved_all] at keptW kept'
  obtain ⟨w3, w5, w12, w13, w14, w15⟩ := keptW
  obtain ⟨c3, c5, c12, c13, c14, c15⟩ := kept'
  have dfW := path2.direction.trans dfC
  rw [hash, ite_eq_right Bool.false_ne_true] at valueW
  have r5W := w5.trans (c5.trans frame)
  obtain ⟨b0, b1, -⟩ := h4.stackBounds
  obtain ⟨pcX, rW, fW, mW, fsW⟩ := w
  dsimp only at *
  subst pcW tlsW
  obtain ⟨-, x, path3, pcX, tlsX, ⟨x4, x5, x15⟩, x0, x2, x12, same⟩ := hashMiss (f := fW)
    (fs := fsW) (out := out) (stop := out + word (24 * [row].length)) (w := witnessFlag R.flags)
    (fixed.linked.work fixed.ses h4.work) room r5W valueW clean
    (by simp only [witnessFlag]; bv_decide)
    (List.forall_mem_cons.mpr ⟨h4.cells (32#64, 4, witnessFlag R.flags)
      (by simp [usedCells, foundCells]), List.forall_mem_cons.mpr ⟨h4.cells (88#64, 4, R.flags)
        (cell (by simp [mainCells, VerifyCall.cells])), List.forall_mem_cons.mpr ⟨b0,
          List.forall_mem_singleton.mpr b1⟩⟩⟩)
  rw [ite_eq_right on] at pcX
  have dfX := path3.direction.trans dfW
  obtain ⟨pcY, rX, fX, mX, fsX⟩ := x
  dsimp only at *
  subst pcX tlsX same
  obtain ⟨-, y, path4, pcY, tlsY, ⟨y4, y5, y15⟩, y0, y2, y12, same⟩ := witnessUsed (f := fX)
    (r := rX) (fs := fsX) (fixed.linked.work fixed.ses h4.work) room (x5.trans r5W)
    (h4.cells (8#64, 1, 1) (by simp [usedCells]))
  exact .code (path.trans (path2.trans (path3.trans path4))) (leaveProgramAccept fixed
    (same.symm ▸ h4.forget used_leave) some (by omega) ⟨⟨pcY, tlsY, path4.direction.trans dfX,
      y4.trans (x4.trans (topW.trans full)), y5.trans (x5.trans r5W),
      y15.trans (x15.trans (w15.trans (c15.trans r15)))⟩,
      lowByte_eq (y12.trans (x12.trans (w12.trans c12))) r12⟩ (y0.trans x0) (y2.trans x2) next)

/-- From the first test after the two scripts to the return, for a locking
script that is a witness program of version 0. Two elements are on the
stack: the version and the program. -/
theorem afterWitness (fixed : VerifyFixed p H lib S base start fs R)
    (code : Witness.Linked p base) (flagsWord : (R.flags.truncate 32).zeroExtend 64 = R.flags)
    (plain : R.flags &&& 64#64 = 0) (clean : R.flags &&& 256#64 = 0)
    (on : witnessFlag R.flags ≠ 0)
    (some : Script.witnessProgram? R.lockCode = some (0, program))
    (runs : R.sigCode = [] →
      Witness.ProgramRuns p H lib S base fs program R.flags R.checker R.witness need verdict)
    (h : VerifyStage H S base start R mine (k + need + 1) u.mem (mainCells R) out cap rows out' cap'
      rows' [])
    (two : R.sigCode = [] → ∃ a b, rows = [a, b])
    (site : RunSite fs R (verifyEntry + 950) u) (r13 : u.regs 13 = out)
    (r3 : u.regs 3 = out + word (24 * rows.length))
    (next : ∀ v, (if R.sigCode = [] then
        VerifyDone p H S base start fs R mine k (spendValue verdict) (spendStatus verdict) v
      else VerifyDone p H S base start fs R mine k 0 40 v) → Served p lib post v) :
    Served p lib post u := by
  have small : program.length ≤ 40 := by
    obtain ⟨op, size, shape, -, le, -⟩ := program_parts some
    rw [shape] at le
    simp only [List.length_cons] at le
    omega
  refine foundProgram fixed h site.1 on some fun v new siteV regsV value nonzero bytes h1 => ?_
  refine testUnlock fixed h1 siteV value fun w siteW regsW keep h2 => ?_
  have w3 := (regsW 3 (by simp)).trans (regsV 3 (by simp))
  have w12 := (regsW 12 (by simp)).trans (regsV 12 (by simp))
  have w13 := (regsW 13 (by simp)).trans (regsV 13 (by simp))
  have bytes2 : ShaReply.argument w.mem new (word program.length) = program := by
    have value : (word program.length).toNat = program.length := Counts.value (by omega)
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
    refine runProgram fixed code flagsWord plain (runs empty) h2 small bytes2 siteW
      fun x siteX regsX status h3 => ?_
    have x3 := (regsX 3 (by simp)).trans (w3.trans r3)
    have x12 := (regsX 12 (by simp)).trans w12
    have x13 := (regsX 13 (by simp)).trans (w13.trans r13)
    cases verdict with
    | error e =>
      exact leaveProgramFailed fixed (h3.forget used_leave) nonzero (by omega) siteX x13 x3 status
        next
    | ok a =>
      obtain ⟨row, row', rfl⟩ := two empty
      refine cutAfter fixed code h3 ⟨siteX, lowByte_eq x12 site.2⟩ fun y siteY h4 => ?_
      exact acceptProgram fixed h4 siteY nonzero small (program_notHash some) on clean next
  · rw [ite_eq_right (by simpa using empty)] at siteW
    simp only [empty, ↓reduceIte] at next
    exact leaveMalleated fixed ((h2.fewer (j := need)).forget used_leave) nonzero (by omega) siteW
      (w13.trans r13) (w3.trans r3) next

end BtcLean.Impl.ISA.X86.ScriptHash
