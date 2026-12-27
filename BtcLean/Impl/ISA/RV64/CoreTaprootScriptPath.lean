import BtcLean.Impl.ISA.RV64.CoreProgramStart
import BtcLean.Impl.ISA.RV64.CoreTaprootCommit
import BtcLean.Impl.ISA.RV64.CoreTaprootItemsCode
import BtcLean.Impl.ISA.RV64.CoreTaprootLeaf
import BtcLean.Impl.ISA.Spend.LeafScriptRule

/-!
  # The script path of RV64 VerifyWitnessProgram up to the run

  Checked claims:
  * A control block of a wrong size and a wrong commitment give the errors of
    the reference.
  * A leaf with another version than 0xc0 is accepted.
  * For a tapscript the execution data has the leaf hash and the annex before
    the script is copied.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend (Tapscript pathRule)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (CheckContext SpendError tapscriptLeafVersion)
open BtcLean.Script.Taproot
open BtcLean.Secp256k1 (Point)
open BtcLean.Serialize
open Core.SecpParse (Faithful)
open CoreEval (Regs)
open CoreScriptHash (VerifySite)
open CoreSpend hiding Linked
open CoreWitness
open ShaReply (argument)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {vec src value status : Word} {C : ProgramCall} {P : SchnorrPlaces}
  {mine : List (Word × Nat)} {k n : Nat} {rows : List StackRow} {script control : StackRow}
  {u : State} {post : State → Prop} {annex : Option (List UInt8)}
  {ctx : CheckContext} {input : TxIn} {out : TxOut} {run : Except SpendError Unit}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The variables at the exit fit in the frame. -/
private theorem entered_fit : programShape.Fits (cellSlots C.entered) := by
  simp only [ProgramCall.entered, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- So do those before the run of the tapscript. -/
private theorem leaf_fit : programShape.Fits (cellSlots (leafCells C)) := by
  simp only [leafCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The result and the status are known before the local script is set. -/
private theorem pathLeave (world : ProgramSetting p H lib S base start C)
    (site : VerifySite (C.leaving value) (programEntry + 262) u) (size : u.regs 14 = 0)
    (h : FrameState H S base start programShape C.sp C.rest mine k m C.entered [])
    (same : u.mem = storeLE 4 m C.err status)
    (low : (status.truncate 32).zeroExtend 64 = status)
    (next : ∀ v, ProgramDone p H S base start C mine k value status v → Served p lib post v) :
    Served p lib post u := by
  have keep : Changes ([(C.err, 4)] ++ spots C.sp []) m u.mem := by
    rw [same]
    simpa [spots] using storeLE_changes
  have after := h.store world.fixed keep (List.forall_mem_singleton.mpr
    ⟨_, List.mem_append_left _ errRest, .refl⟩) (by simp [FrameShape.Fits]) (by simp) entered_fit
  refine programRelease world site (data := C.sp + 152#64) (cap := 0) (bytes := []) size
    (emptyScript ?_) (after.forget fun v mem => ?_) (same ▸ status_read low) next
  · rw [BitVec.add_assoc]
    exact after.cells _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ mem

/-- The function follows the rule for the last two items besides the annex.
It returns the result unless it has to run the tapscript. -/
theorem scriptPath (sha : lib.Covers (CoreSha.library p))
    (order : lib.Covers (Compare.library p)) (cover : lib.Covers (XOnly.library p encode))
    (rep : Faithful encode pair) (world : ProgramSetting p H lib S base start C)
    (spend : Spending p H lib S base P ctx input out) (tools : Committing p H S base)
    (size : C.hash.length = 32) (items : RowsInput H p.readable S base src rows)
    (scriptAt : rows[n]? = some script) (controlAt : rows[n + 1]? = some control)
    (plain : C.flags &&& 262144#64 = 0)
    (h : Marked H S base start vec src C mine k (n + 2) annex u)
    (next : ∀ v, ProgramDone p H S base start C mine k
      (spendValue (pathRule C.hash control.bytes script.bytes run))
      (spendStatus (pathRule C.hash control.bytes script.bytes run)) v → Served p lib post v)
    (exec : Tapscript C.hash control.bytes script.bytes → ∀ v,
      Leaf p H S base start vec src C mine k n annex script.bytes v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  obtain ⟨site, checked, present, digest, frame0⟩ := h
  rw [ite_eq_right (by omega)] at site
  have linked := world.linked.work fixed.ses frame0.work
  obtain ⟨lt, controlIs⟩ := List.getElem?_eq_some_iff.mp controlAt
  have mem : control ∈ rows := controlIs ▸ List.getElem_mem lt
  have item := items.now frame0.work lt
  rw [controlIs] at item
  have few := items.few
  have field {m : Memory}
      (h : FrameState H S base start programShape C.sp C.rest mine k m (markedCells C) []) :
      readLE m (C.sp + 180#64) 4 = 0 := by
    have := (emptyScript (obj := C.sp + 152#64) (by
      rw [BitVec.add_assoc]
      exact h.cells (176#64, 8, 0) (by simp [markedCells]))).field
    rwa [BitVec.add_assoc] at this
  have entered {m : Memory}
      (h : FrameState H S base start programShape C.sp C.rest mine k m (markedCells C) []) :
      FrameState H S base start programShape C.sp C.rest mine k m C.entered [] :=
    h.forget fun _ own => List.mem_append_right _ own
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, rest⟩ := controlSize linked fixed.room hold
    (by simpa using item.read.field 0 16 (by decide)) item.even (rowFar fixed items lt) item.first
    item.last item.small (by omega) (field frame0) world.errSome world.stored
  refine .code path ?_
  by_cases fits : controlFits control.bytes.length
  swap
  · -- The control block has a wrong size.
    rw [ite_eq_right fits] at rest
    obtain ⟨pcT, regs, size0, same⟩ := rest
    have none : ControlBlock.parse control.bytes = none :=
      ControlBlock.parse_eq_none_of_length fun d le same => fits (by
        have : d ≤ 128 := le
        unfold controlFits
        omega)
    simp only [pathRule, none] at next
    exact pathLeave world ⟨pcT, regs⟩ size0 (entered frame0) same (by decide) next
  rw [ite_eq_left fits] at rest
  obtain ⟨pcT, regs, r25, r15, r13, same⟩ := rest
  obtain ⟨depth, length, le⟩ : ∃ d, control.bytes.length = 33 + 32 * d ∧ d ≤ 128 := by
    unfold controlFits at fits
    exact ⟨(control.bytes.length - 33) / 32, by omega, by omega⟩
  rw [← same] at frame0 checked present digest
  refine commitment sha order cover rep world spend tools size items scriptAt controlAt length le
    frame0 ⟨pcT, regs⟩ r25 r15 r13 fun v h1 verdict hash => ?_
  have data : argument base control.ptr (word (33 + 32 * depth)) = control.bytes := by
    rw [← length, ← controlIs]
    exact (items.headers (n + 1) lt).data
  have parsed := Core.ControlBytes.parse (m := base) (a := control.ptr) le
  rw [data] at parsed
  have frameV := commitFrame world frame0 h1.keep
  have linkedV := world.linked.work fixed.ses frameV.work
  have itemV := items.now frameV.work lt
  rw [controlIs] at itemV
  have byte := firstByte items frameV.work (blockPart (z := CoreTapCheck.block)
    (d := 18446744073709551424#64) fixed (by decide)) mem (by omega)
  have far : Far C.sp control.ptr 1 := fun i lt =>
    ((items.rowAway control mem).mono fixed.frame.inside).reads i (by dsimp only; omega)
  obtain ⟨⟨pcV, regsV⟩, keepV⟩ := h1
  obtain ⟨pcU, rV, mV⟩ := v
  dsimp only at *
  subst pcV
  by_cases holds : verifyScriptPath C.hash control.bytes script.bytes = true
  swap
  · -- The output key does not commit to the script.
    rw [ite_eq_right holds] at verdict
    obtain ⟨w, path, pcW, regsW, size0, memW⟩ := tweakBad linkedV fixed.room regsV verdict
      (field frameV) world.errSome world.stored
    simp only [pathRule, parsed, Bool.eq_false_iff.mpr holds, Bool.not_false, ↓reduceIte] at next
    exact .code path (pathLeave world ⟨pcW, regsW⟩ size0 (entered frameV) memW (by decide) next)
  rw [ite_eq_left holds] at verdict
  obtain ⟨w, path, rest⟩ := leafChoice linkedV fixed.room regsV verdict
    (by simpa using itemV.read.field 0 8 (by decide)) itemV.even itemV.first
    (by simpa using itemV.source.field 0 1 (by omega)) far (field frameV) world.errSome
    world.stored
  refine .code path ?_
  have mark : Changes (spots C.sp [(552#64, 1)]) mV (storeLE 1 mV (C.sp + 552#64) 1) :=
    storeLE_changes.mono (by simp [spots])
  have versionIs : UInt8.ofBitVec (base control.ptr) &&& 0xfe = tapscriptLeafVersion ↔
      readLE mV control.ptr 1 &&& 254#64 = 192#64 := by
    have wide : readLE mV control.ptr 1 = (base control.ptr).zeroExtend 64 := by
      rw [← byte]
      simp [readLE]
    rw [wide]
    generalize base control.ptr = b
    revert b
    decide
  by_cases version : readLE mV control.ptr 1 &&& 254#64 = 192#64
  swap
  · -- Core accepts leaves with other versions.
    rw [ite_eq_right version] at rest
    obtain ⟨pcW, size0, rest⟩ := rest
    rw [ite_eq_left plain] at rest
    simp only [pathRule, parsed, holds, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      versionIs, version] at next
    refine pathLeave world ⟨pcW, rest.1⟩ size0 ((entered frameV).store (rs := [])
      (os := [(552#64, 1)]) fixed mark (by simp) (by decide) ?_ entered_fit) rest.2 (by decide) next
    simp only [ProgramCall.entered, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide
  -- The leaf is a tapscript.
  rw [ite_eq_left version] at rest
  obtain ⟨pcW, regsW, -, memW⟩ := rest
  have same := versionIs.mpr version
  have allW : Changes (spots C.sp (commitSlots ++ [(552#64, 1)])) t.mem w.mem :=
    slotsAppend keepV (memW ▸ mark)
  refine exec ⟨⟨_, parsed, same⟩, holds⟩ w {
    site := ⟨pcW, regsW⟩
    data := {
      checked := (slotWord allW (by decide)).trans checked
      present := (slotWord allW (by decide)).trans present
      digest := fun a is => (slotString allW (by decide)).trans (digest a is)
      marked := by rw [memW]; exact X86.StackReads.one ..
      hash := by rw [memW, slotString mark (by decide), hash, same] }
    frame := (frame0.forget (news := leafCells C) fun v own => ?_).store (rs := [])
      (os := commitSlots ++ [(552#64, 1)]) fixed (List.nil_append _ ▸ allW) (by simp)
      (by decide) ?_ leaf_fit }
  · simp only [markedCells, leafCells, List.mem_cons, List.cons_append, List.nil_append] at own ⊢
    tauto
  · simp only [commitSlots, leafCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    decide

end BtcLean.Impl.ISA.RV64.CoreTaproot
