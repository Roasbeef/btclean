import BtcLean.Impl.ISA.X86.CoreTaprootCommit
import BtcLean.Impl.ISA.X86.CoreTaprootControlCode
import BtcLean.Impl.ISA.X86.CoreTaprootLeaf
import BtcLean.Impl.ISA.X86.CoreTaprootMarked
import BtcLean.Impl.ISA.X86.ScriptHashResult

/-!
  # The Taproot script path in x86-64 VerifyWitnessProgram

  Checked claims:
  * A control block of the wrong size and a wrong commitment have the errors
    of the reference.
  * A leaf with an unknown version is valid.
  * Otherwise the function goes on to run the tapscript, with the leaf hash in
    the execution data.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked Spending
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (CheckContext SpendError tapscriptLeafVersion)
open BtcLean.Script.Taproot
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open Core.SecpParse (Faithful)
open ShaReply (argument)
open StackBlock (spots)
open Witness

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs vec src : Word} {C : ProgramCall} {P : SchnorrPlaces}
  {mine : List (Word × Nat)} {k n : Nat} {rows : List StackRow} {script control : StackRow}
  {u : State} {post : State → Prop} {annex : Option (List UInt8)}
  {ctx : CheckContext} {input : TxIn} {out : TxOut} {run : Except SpendError Unit}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- BIP341 for the control block and the script. `run` is the result of the
tapscript. -/
def pathRule (program control script : List UInt8) (run : Except SpendError Unit) :
    Except SpendError Unit :=
  match ControlBlock.parse control with
  | none => .error .taprootWrongControlSize
  | some cb =>
    if !verifyScriptPath program control script then .error .witnessProgramMismatch
    else if cb.leafVersion = tapscriptLeafVersion then run
    else .ok ()

/-- The commitment holds for a leaf with the tapscript version. -/
def Tapscript (program control script : List UInt8) : Prop :=
  (∃ cb, ControlBlock.parse control = some cb ∧ cb.leafVersion = tapscriptLeafVersion) ∧
    verifyScriptPath program control script = true

/-- The function follows the rule for the last two items besides the annex.
It returns the result unless it has to run the tapscript. -/
theorem scriptPath (sha : lib.Covers (CoreSha.library p))
    (order : lib.Covers (compareLibrary p)) (cover : lib.Covers (XOnly.library p encode))
    (rep : Faithful encode pair) (world : ProgramSetting p H lib S base start fs C)
    (spend : Spending p H lib S base P ctx input out) (tools : Committing p H S base)
    (size : C.hash.length = 32) (items : RowsInput H p.readable S base src rows)
    (scriptAt : rows[n]? = some script) (controlAt : rows[n + 1]? = some control)
    (plain : C.flags &&& 262144#64 = 0)
    (h : Marked p H S base start fs vec src C mine k (n + 2) annex u)
    (next : ∀ v, ProgramDone p H S base start fs C mine k
      (spendValue (pathRule C.hash control.bytes script.bytes run))
      (spendStatus (pathRule C.hash control.bytes script.bytes run)) v → Served p lib post v)
    (exec : Tapscript C.hash control.bytes script.bytes → ∀ v,
      Leaf p H S base start fs vec src C mine k (n + 2) annex script.bytes v →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  obtain ⟨site, checked, present, digest, frame0⟩ := h
  rw [ite_eq_right (by omega)] at site
  have linked := world.linked.work fixed.ses frame0.work
  obtain ⟨lt, controlIs⟩ := List.getElem?_eq_some_iff.mp controlAt
  have mem : control ∈ rows := controlIs ▸ List.getElem_mem lt
  have item := items.now frame0.work lt
  rw [controlIs] at item
  have small := item.small
  have before : FrameState H S base start programShape C.sp C.rest mine k u.mem
      (leafCells C (n + 2)) [] := frame0.forget fun v own => by
    simp only [markCells, leafCells, ProgramCall.building, List.mem_cons] at own ⊢
    tauto
  have base0 : FrameState H S base start programShape C.sp C.rest mine k u.mem (checkCells C) [] :=
    before.forget fun v own => by
      simp only [leafCells, checkCells, List.mem_cons] at own ⊢
      tauto
  have count := before.cells (32#64, 8, word (n + 2)) (by simp [leafCells])
  have empty := base0.cells (140#64, 4, 0) List.mem_cons_self
  have errGap := (statusApart world (o := 140#64) (n := 4) (by decide)).symm.reads
  have slotGap := statusApart world (o := 56#64) (n := 1) (by decide)
  have slot := frame0.cells (56#64, 8, C.program) (by simp [markCells, ProgramCall.building])
  have site0 := site
  obtain ⟨⟨pc, tls, df, top, frame⟩, status, at_, bare, witness⟩ := site
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  by_cases fits : 33 ≤ control.bytes.length ∧ control.bytes.length ≤ 4129 ∧
      (control.bytes.length - 33) % 32 = 0
  swap
  · -- The control block has a wrong size.
    have none : ControlBlock.parse control.bytes = none :=
      ControlBlock.parse_eq_none_of_length fun d le same => fits (by
        have : d ≤ 128 := le
        omega)
    obtain ⟨-, t, path, heap, pcT, tlsT, zero, r4, r5, keep, memT⟩ := controlBad (f := f)
      (fs := fsV) linked fixed.room frame count at_ rfl (item.read.head 16 (by decide)) item.first
      item.last (by omega) fits status world.errSome world.stored empty errGap
    have far : Changes (spots C.sp [(24#64, 8)]) m heap := keep
    have h1 := base0.store (rs := []) (os := [(24#64, 8)]) fixed far (by simp) (by decide) (by
      simp only [checkCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide) check_fit
    refine .code path (leave world h1 ⟨pcT, tlsT, path.direction.trans df, r4.trans top,
      r5.trans frame⟩ zero ?_ (value := 0) (status := 47) ?_ ?_ ?_)
    · rw [memT]
      exact ((storeLE_changes (n := 4)).mono (by simp)).trans
        ((storeLE_changes (n := 1)).mono (by simp [spots]))
    · rw [memT, StackReads.one]
      exact congrArg (·.zeroExtend 64) bare
    · rw [memT]
      exact ((storeLE_changes (n := 1)).read (.single slotGap.reads)).trans (StackReads.four ..)
    · simp only [pathRule, none] at next
      exact next
  obtain ⟨depth, length, le⟩ : ∃ d, control.bytes.length = 33 + 32 * d ∧ d ≤ 128 :=
    ⟨(control.bytes.length - 33) / 32, by omega, by omega⟩
  obtain ⟨-, t, path, pcT, tlsT, r1, r2, r12, regs, keep, zero⟩ := controlFits (f := f) (fs := fsV)
    linked fixed.room frame count at_ rfl (item.read.head 16 (by decide)) item.first item.last
    length le
  refine .code path ?_
  have stage : Stage C fsV vec src (src + word (24 * (n + 1))) (programEntry + 1613) m t := by
    have same (j : Nat) (a : j ≠ 0) (b : j ≠ 1) (c : j ≠ 2) (d : j ≠ 12) := regs j a b c d
    exact ⟨⟨⟨pcT, tlsT, path.direction.trans df,
      (same 4 (by decide) (by decide) (by decide) (by decide)).trans top,
      (same 5 (by decide) (by decide) (by decide) (by decide)).trans frame⟩,
      (same 13 (by decide) (by decide) (by decide) (by decide)).trans status,
      (same 14 (by decide) (by decide) (by decide) (by decide)).trans at_,
      (congrArg (·.truncate 8) (same 15 (by decide) (by decide) (by decide) (by decide))).trans
        bare, (same 3 (by decide) (by decide) (by decide) (by decide)).trans witness⟩, r12,
      StackBlock.spots_cover keep (by decide)⟩
  refine commitment sha order cover rep world spend tools size items scriptAt controlAt length le
    base0 stage r2 r1 ((slotWord keep (by decide)).trans slot) fun v h1 value hash row index => ?_
  have data : argument base control.ptr (word (33 + 32 * depth)) = control.bytes := by
    rw [← length, ← controlIs]
    exact (items.headers (n + 1) lt).data
  have parsed := Core.ControlBytes.parse (m := base) (a := control.ptr) le
  rw [data] at parsed
  have frameV := commitFrame world base0 h1.keep
  have linkedV := world.linked.work fixed.ses frameV.work
  have emptyV := frameV.cells (140#64, 4, 0) List.mem_cons_self
  have h1' := h1
  obtain ⟨⟨⟨pcV, tlsV, dfV, topV, frameR⟩, statusV, atV, bareV, witnessV⟩, lastV, keepV⟩ := h1
  obtain ⟨pcU, rV, fV, mV, fsU⟩ := v
  dsimp only at *
  subst pcV tlsV
  by_cases holds : verifyScriptPath C.hash control.bytes script.bytes = true
  swap
  · -- The output key does not commit to the script.
    rw [ite_eq_right holds] at value
    obtain ⟨-, w, path, pcW, tlsW, zero, regsW, memW⟩ := tweakBad (f := fV) (fs := fsU) linkedV
      fixed.room frameR statusV world.errSome world.stored emptyV value
    refine .code path (leave world frameV ⟨pcW, tlsW, path.direction.trans dfV,
      (regsW 4 (by decide)).trans topV, (regsW 5 (by decide)).trans frameR⟩ zero ?_
      (value := 0) (status := 39) ?_ ?_ ?_)
    · rw [memW]
      exact ((storeLE_changes (n := 1)).mono (by simp [spots])).trans
        ((storeLE_changes (n := 4)).mono (by simp))
    · rw [memW]
      refine ((storeLE_changes (n := 4)).read (.single slotGap.symm.reads)).trans ?_
      rw [StackReads.one, value]
      rfl
    · rw [memW]
      exact StackReads.four ..
    · simp only [pathRule, parsed, Bool.eq_false_iff.mpr holds, Bool.not_false,
        ↓reduceIte] at next
      exact next
  rw [ite_eq_left holds] at value
  obtain ⟨-, w, path, pcW, tlsW, regsW, memW⟩ := tweakGood (f := fV) (fs := fsU) linkedV fixed.room
    frameR value
  refine .code path ?_
  have keepW : Changes (spots C.sp [(56#64, 1)]) mV w.mem := by
    rw [memW]
    exact (storeLE_changes (n := 1)).mono (by simp [spots])
  have stageW : Changes (spots C.sp commitSlots) m w.mem :=
    keepV.trans (StackBlock.spots_cover keepW (by decide))
  have frameW := commitFrame world base0 stageW
  have linkedW := world.linked.work fixed.ses frameW.work
  have one : readLE w.mem (C.sp + 56#64) 1 = 1 := by
    rw [memW, StackReads.one, value]
    rfl
  have itemW := items.now frameW.work lt
  rw [controlIs] at itemW
  have byte := firstByte items frameW.work (blockPart (z := CoreTapCheck.block)
    (d := 18446744073709551440#64) fixed (by decide)) mem (by omega)
  have far : Far C.sp control.ptr 1 := fun i lt =>
    ((items.rowAway control mem).mono fixed.frame.inside).reads i (by dsimp only; omega)
  have dfW := path.direction.trans dfV
  obtain ⟨pcU, rW, fW, mW, fsT⟩ := w
  dsimp only at *
  subst pcW tlsW regsW
  have versionIs : UInt8.ofBitVec (base control.ptr) &&& 0xfe = tapscriptLeafVersion ↔
      (readLE mW control.ptr 1).truncate 8 &&& 0xfe#8 = 0xc0#8 := by
    rw [byte]
    exact ⟨congrArg UInt8.toBitVec, congrArg UInt8.ofBitVec⟩
  by_cases version : (readLE mW control.ptr 1).truncate 8 &&& 0xfe#8 = 0xc0#8
  swap
  · -- Core accepts leaves with other versions.
    obtain ⟨-, x, path, pcX, tlsX, zero, regsX, memX⟩ := leafUnknown (f := fW) (fs := fsT) linkedW
      fixed.room frameR lastV (itemW.read.head 8 (by decide)) itemW.first
      (itemW.source.head 1 (by omega)) far version
      (frameW.cells (52#64, 4, C.flags) (by simp [checkCells, ProgramCall.cells])) plain statusV
      world.errSome world.stored (frameW.cells (140#64, 4, 0) List.mem_cons_self)
    have keepX : Changes (spots C.sp [(528#64, 1)]) mW (storeLE 1 mW (C.sp + 528#64) 1) :=
      (storeLE_changes (n := 1)).mono (by simp [spots])
    have frameX := commitFrame world base0
      (stageW.trans (StackBlock.spots_cover keepX (by decide)))
    refine .code path (leave world frameX ⟨pcX, tlsX, path.direction.trans dfW,
      (regsX 4 (by decide)).trans topV, (regsX 5 (by decide)).trans frameR⟩ zero ?_
      (value := 1) (status := 0) ?_ ?_ ?_)
    · rw [memX]
      exact (storeLE_changes (n := 4)).mono (by simp)
    · rw [memX]
      exact ((storeLE_changes (n := 4)).read (.single slotGap.symm.reads)).trans
        ((slotWord (n := 1) keepX (by decide)).trans one)
    · rw [memX]
      exact StackReads.four ..
    · simp only [pathRule, parsed, holds, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        versionIs, version] at next
      exact next
  -- The leaf is a tapscript.
  have same := versionIs.mpr version
  obtain ⟨-, x, path, pcX, tlsX, regsX, memX⟩ := leafTapscript (f := fW) (fs := fsT) linkedW
    fixed.room frameR lastV (itemW.read.head 8 (by decide)) itemW.first
    (itemW.source.head 1 (by omega)) far version
  have keepX : Changes (spots C.sp [(528#64, 1)]) mW x.mem := by
    rw [memX]
    exact (storeLE_changes (n := 1)).mono (by simp [spots])
  have allX : Changes (spots C.sp commitSlots) m x.mem :=
    stageW.trans (StackBlock.spots_cover keepX (by decide))
  refine .code path (exec ⟨⟨_, parsed, same⟩, holds⟩ x {
    site := ⟨⟨pcX, tlsX, path.direction.trans dfW, (regsX 4 (by decide)).trans topV,
      (regsX 5 (by decide)).trans frameR⟩, (regsX 13 (by decide)).trans statusV,
      (regsX 14 (by decide)).trans atV,
      (congrArg (·.truncate 8) (regsX 15 (by decide))).trans bareV,
      (regsX 3 (by decide)).trans witnessV⟩
    result := (slotWord keepX (by decide)).trans one
    data := {
      checked := (slotWord allX (by decide)).trans checked
      present := (slotWord allX (by decide)).trans present
      digest := fun a is => (slotString allX (by decide)).trans (digest a is)
      marked := by rw [memX]; exact StackReads.one ..
      hash := by
        rw [slotString keepX (by decide), slotString keepW (by decide), hash, same] }
    item := by
      rw [Nat.add_sub_cancel]
      exact (slotWord keepX (by decide)).trans ((slotWord keepW (by decide)).trans row)
    index := (slotWord keepX (by decide)).trans ((slotWord keepW (by decide)).trans
      (index.trans zero))
    frame := before.store (rs := []) (os := commitSlots) fixed allX (by simp) commit_fit (by
      simp only [commitSlots, leafCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide) (by
      simp only [leafCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide) })

end BtcLean.Impl.ISA.X86.CoreTaproot
