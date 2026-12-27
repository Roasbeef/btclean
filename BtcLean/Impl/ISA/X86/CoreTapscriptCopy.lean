import BtcLean.Impl.ISA.X86.CoreTaprootCopyCode
import BtcLean.Impl.ISA.X86.CoreTaprootLeaf
import BtcLean.Impl.ISA.X86.CoreTaprootStage
import BtcLean.Impl.ISA.X86.FrameRequest

/-!
  # The copy of a tapscript on x86-64

  VerifyWitnessProgram copies the tapscript into a temporary object at
  offset 304 of its frame. A script of more than 28 bytes gets a block of
  its own.

  Checked claims:
  * The temporary object holds the tapscript.
  * The execution data and the local variables stay as they are.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)
open Witness

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs vec src : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k n : Nat} {rows : List StackRow} {script : StackRow} {u : State}
  {post : State → Prop} {annex : Option (List UInt8)}

/-- The variables lie above the stack of the calls. -/
private theorem leaf_clear : Clearance programShape (leafCells C n) := by
  simp only [Clearance, leafCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The slots of the copy avoid the variables. -/
private theorem copy_apart : ∀ o ∈ [((16#64 : Word), 8), (56#64, 8), (304#64, 32), (304#64, 28)],
    ∀ z ∈ cellSlots (leafCells C n), SlotsApart o z := by
  simp only [leafCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The slots of the copy miss the execution data. -/
private theorem dataClear {os : List (Word × Nat)} (gap : ∀ o ∈ os, SlotsApart o (528#64, 74)) :
    Clear (spots C.sp os) (C.sp + 528#64) 74 :=
  Clear.apart (r := (C.sp + 528#64, 74)) fun r mem => by
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact (gap o own).spots (s := (528#64, 74))

/-- A block from malloc. The bytes that the program owns outside the stack of
the call keep their values. -/
private theorem requestKeeps {A : FrameShape} {sp : Word} {vals : List (Word × Nat × Word)}
    {blocks : List (Word × Nat)} {g : Nat → Word} {back : Word} {l : Nat} {t : State}
    (h : FrameState H S base start A sp C.rest mine (k + units l) t.mem vals blocks)
    (fixed : FrameFixed p H lib S base fs A sp C.rest) (above : Clearance A vals)
    (call : Calling sp fs g m (HeapService.malloc).base back t) (df : t.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (count : t.regs 7 = word l) (pos : 0 < l)
    (limit : l ≤ largeLimit)
    (next : ∀ v, CallSite sp fs g back v → v.regs 0 ≠ 0 → H.Keeps [callRange sp] t.mem v.mem →
      FrameState H S base start A sp C.rest mine k v.mem vals ((v.regs 0, l) :: blocks) →
      Served p lib post v) : Served p lib post t := by
  obtain ⟨names, trail, listed⟩ := h.trail
  have scratch : ∃ r ∈ A.range sp :: C.rest, Part (callRange sp) r :=
    ⟨A.range sp, List.mem_cons_self, A.slots fixed.calls _ (by simp [spots, callSlots, callRange])⟩
  refine CheckSig.requestLarge fixed.ses fixed.frame
    (fixed.usable.low _ (List.mem_singleton_self _)) fixed.usable.small call df user h.work
    trail scratch count pos limit
    fun v site grant work trail' => ?_
  exact next v site grant.nonzero grant.keeps ⟨h.kept (rs := []) (os := callSlots) fixed
    grant.keeps (by simp) above.gap above.fits, work, _, trail', List.forall_mem_cons.mpr
      ⟨List.mem_cons_self, fun b mem => List.mem_cons_of_mem _ (listed b mem)⟩⟩

/-- The tapscript goes into the temporary object at offset 304. -/
theorem tapCopy (world : ProgramSetting p H lib S base start fs C)
    (input : RowsInput H p.readable S base src rows) (scriptAt : rows[n]? = some script)
    (h : Leaf p H S base start fs vec src C mine (k + units script.bytes.length)
      (n + 2) annex script.bytes u)
    (next : ∀ v q cap, ProgramSite C fs (programEntry + 2446) v → v.regs 3 = vec →
      v.regs 13 = C.err → v.regs 14 = src →
      HeapScript v.mem (C.sp + 304#64) q cap script.bytes →
      TapData v.mem C.sp annex script.bytes →
      FrameState H S base start programShape C.sp C.rest mine k v.mem (leafCells C (n + 2))
        (scriptBlocks q cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  obtain ⟨site, -, data, item, index, frame0⟩ := h
  rw [Nat.add_sub_cancel] at item
  have linked := world.linked.work fixed.ses frame0.work
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp scriptAt
  have mem := List.getElem_mem lt
  have now := input.now frame0.work lt
  have small := now.small
  obtain ⟨⟨pc, tls, df, top, frame⟩, status, items, -, witness⟩ := site
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, heap, keep, rest⟩ := copyOpen (f := f) (fs := fsV) linked fixed.room top
    frame df item index (now.read.head 16 (by decide)) now.first now.last small
  have frame1 := frame0.store (rs := []) (os := [(16#64, 8), (56#64, 8), (304#64, 32)]) fixed keep
    (by simp) (by decide) (fun o mem => copy_apart o (by simp at mem ⊢; tauto)) leaf_clear.fits
  have data1 := data.keep keep (dataClear (by decide))
  have dfT := path.direction.trans df
  have value : (word rows[n].bytes.length).toNat = rows[n].bytes.length := Counts.value (by omega)
  have away := input.rowAway _ mem
  have rowClear {os : List (Word × Nat)} (fit : programShape.Fits os) :
      Clear (spots C.sp os) rows[n].ptr (word rows[n].bytes.length).toNat := by
    rw [value]
    exact Clear.apart (r := (rows[n].ptr, rows[n].bytes.length)) fun q own =>
      away.mono (fixed.stacked fit q own)
  have bytes1 : ShaReply.argument heap rows[n].ptr (word rows[n].bytes.length) = rows[n].bytes :=
    (keep.argument (rowClear (by decide))).trans now.data
  refine .code path ?_
  by_cases short : rows[n].bytes.length ≤ 28
  · rw [ite_eq_left short] at rest
    obtain ⟨pcT, tlsT, r0, r1, r2, r12, kept, memT, size⟩ := rest
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true] at kept
    obtain ⟨k3, k4, k5, k13, k14⟩ := kept
    rw [← memT] at frame1 data1 size bytes1
    obtain ⟨pcU, r', f', m', fsV'⟩ := t
    dsimp only at *
    subst pcT tlsT
    have object : Part (C.sp + 304#64, 28) S :=
      fixed.stacked (os := [(304#64, 28)]) (by decide) _ (by simp [spots])
    have inside {o : Word × Nat} (gap : SlotsApart (304#64, 28) o) :
        DisjointRead (C.sp + 304#64) rows[n].bytes.length (C.sp + o.1) o.2 :=
      ((SlotsApart.spots (sp := C.sp) gap).mono (.head short)).reads
    obtain ⟨-, w, path', pcW, tlsW, copied, regsW⟩ := copyLoop (f := f') (fs := fsV')
      (world.linked.work fixed.ses frame1.work) r2 r0 r1 r12 small now.source
      ((fixed.room.store 304#64 28 (by decide)).head _ short)
      (away.mono (Part.trans (.head short) object))
    have wide : Changes ([] ++ spots C.sp [(304#64, 28)]) m' w.mem :=
      copied.changes.parts (List.forall_mem_singleton.mpr
        ⟨_, List.mem_singleton_self _, .head short⟩)
    have frame2 := (frame1.store (rs := []) (os := [(304#64, 28)]) fixed wide (by simp)
      (by decide) (fun o mem => copy_apart o (by simp at mem ⊢; simp [mem])) leaf_clear.fits).fewer
    have temp : HeapScript w.mem (C.sp + 304#64) (C.sp + 304#64) 0 rows[n].bytes := by
      refine ⟨.inl ⟨short, rfl, rfl, ?_⟩, ?_⟩
      · rw [BitVec.add_assoc]
        exact (copied.changes.read (.single (inside (o := (332#64, 4)) (by decide)))).trans size
      · exact (copied.argument (by omega)).trans bytes1
    refine .code path' (next w _ _ ⟨pcW, tlsW, path'.direction.trans dfT,
      (regsW 4 (by decide) (by decide)).trans (k4.trans top),
      (regsW 5 (by decide) (by decide)).trans (k5.trans frame)⟩
      ((regsW 3 (by decide) (by decide)).trans (k3.trans witness))
      ((regsW 13 (by decide) (by decide)).trans (k13.trans status))
      ((regsW 14 (by decide) (by decide)).trans (k14.trans items)) temp
      (data1.keep copied.changes (.single (inside (o := (528#64, 74)) (by decide)))) frame2)
  · rw [ite_eq_right short] at rest
    obtain ⟨call, r7, size, from_⟩ := rest
    have large : 28 < rows[n].bytes.length := by omega
    let vals := (56#64, 8, word rows[n].bytes.length) :: (16#64, 8, rows[n].ptr) ::
      (24#64, 8, (0 : Word)) :: leafCells C (n + 2)
    have above : Clearance programShape vals := by
      simp only [vals, Clearance, leafCells, ProgramCall.cells, cellSlots, List.map_cons,
        List.map_nil]
      decide
    have h2 : FrameState H S base start programShape C.sp C.rest mine
        (k + units rows[n].bytes.length) heap vals [] :=
      { frame1 with cells := List.forall_mem_cons.mpr ⟨size, List.forall_mem_cons.mpr ⟨from_,
          List.forall_mem_cons.mpr ⟨(slotWord keep (by decide)).trans index, frame1.cells⟩⟩⟩ }
    have h2' := h2.call fixed above call
    have dataT := data1.keep (callChanges call) (dataClear (by decide))
    have execPart : Part (C.sp + 528#64, 74) S :=
      fixed.stacked (os := [(528#64, 74)]) (by decide) _ (by simp [spots])
    have execOwn := h2'.work.owned ⟨S, List.mem_cons_self, execPart⟩
    refine requestKeeps h2' fixed above call dfT (by decide) r7 (by omega)
      (small.trans (by decide)) fun v at_ some held h3 => ?_
    have dataV := dataT.held held execOwn (by
      unfold callRange
      exact .single (SlotsApart.spots (sp := C.sp) (r := (18446744073709547512#64, 4096))
        (s := (528#64, 74)) (by decide)).reads)
    obtain ⟨pcU, r', f', m', fsV'⟩ := v
    obtain ⟨pcV, topV, kept, tlsV, dfV⟩ := at_
    dsimp only at *
    subst pcV tlsV
    rw [calleeSaved_all] at kept
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept
    obtain ⟨k3, k5, k12, k13, k14, -⟩ := kept
    obtain ⟨-, w, path', pcW, tlsW, r0W, r1W, r2W, r12W, keptW, keepW, cellsW⟩ := copyGranted
      (f := f') (fs := fsV') (world.linked.work fixed.ses h3.work) fixed.room (k5.trans frame)
      some rfl k12 (h3.cells _ List.mem_cons_self)
      (h3.cells (16#64, 8, rows[n].ptr) (by simp [vals]))
      (h3.cells (24#64, 8, 0) (by simp [vals])) small
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true] at keptW
    obtain ⟨j3, j4, j5, j13, j14⟩ := keptW
    have h4 := (h3.forget (news := leafCells C (n + 2)) fun v mem => by
        simp only [vals, List.mem_cons] at mem ⊢
        tauto).store (rs := []) (os := [(304#64, 32)]) fixed keepW (by simp) (by decide)
      (fun o mem => copy_apart o (by simp at mem ⊢; tauto)) leaf_clear.fits
    rw [← scriptBlocks_some large] at h4
    have dataW := dataV.keep keepW (dataClear (by decide))
    have bytesW := (input.now h4.work lt).data
    have inBlocks : (r' 0, rows[n].bytes.length) ∈ scriptBlocks (r' 0) rows[n].bytes.length := by
      simp [scriptBlocks_some large]
    obtain ⟨pcU, r'', f'', m'', fsV''⟩ := w
    dsimp only at *
    subst pcW tlsW
    have write : UserSpan p.writable (r' 0) rows[n].bytes.length :=
      fixed.ses.writable h4.work (r := (r' 0, rows[n].bytes.length))
        ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ inBlocks), .refl⟩
        (lt_of_le_of_lt small (by decide))
    have apart : Apart (r' 0, rows[n].bytes.length) (rows[n].ptr, rows[n].bytes.length) :=
      h4.work.foreign (r := (rows[n].ptr, rows[n].bytes.length)) (input.rowOwned _ mem)
        (List.mem_append_left _ inBlocks)
    obtain ⟨-, x, path'', pcX, tlsX, copied, regsX⟩ := copyLoop (f := f'') (fs := fsV'')
      (world.linked.work fixed.ses h4.work) r2W r0W r1W r12W small now.source write apart
    have blockGap {o : Word × Nat} (fit : programShape.Fits [o]) :
        Clear [(r' 0, rows[n].bytes.length)] (C.sp + o.1) o.2 :=
      .single (FrameState.away h4 (r := (C.sp + o.1, o.2))
        (fixed.stacked fit _ (List.mem_singleton_self _)) _ inBlocks).symm.reads
    have temp : HeapScript x.mem (C.sp + 304#64) (r' 0) rows[n].bytes.length rows[n].bytes := by
      refine ⟨.inr ⟨large, ⟨?_, ?_, ?_, le_rfl, by omega⟩⟩, (copied.argument (by omega)).trans
        bytesW⟩
      · rw [BitVec.add_assoc]
        exact (copied.changes.read (blockGap (o := (332#64, 4)) (by decide))).trans
          (cellsW (332#64, 4, word (rows[n].bytes.length + 29)) (by simp))
      · exact (copied.changes.read (blockGap (o := (304#64, 8)) (by decide))).trans
          (cellsW _ List.mem_cons_self)
      · rw [BitVec.add_assoc]
        exact (copied.changes.read (blockGap (o := (312#64, 4)) (by decide))).trans
          (cellsW (312#64, 4, word rows[n].bytes.length) (by simp))
    have frame5 := h4.store (rs := [(r' 0, rows[n].bytes.length)]) (os := []) fixed
      (by simpa [spots] using copied.changes)
      (List.forall_mem_singleton.mpr ⟨_, List.mem_append_right _ inBlocks, .refl⟩)
      (by simp) (by simp) leaf_clear.fits
    refine .code path' (.code path'' (next x _ _ ⟨pcX, tlsX,
      path''.direction.trans (path'.direction.trans dfV),
      (regsX 4 (by decide) (by decide)).trans (j4.trans topV),
      (regsX 5 (by decide) (by decide)).trans (j5.trans (k5.trans frame))⟩
      ((regsX 3 (by decide) (by decide)).trans (j3.trans (k3.trans witness)))
      ((regsX 13 (by decide) (by decide)).trans (j13.trans (k13.trans status)))
      ((regsX 14 (by decide) (by decide)).trans (j14.trans (k14.trans items))) temp
      (dataW.keep copied.changes (blockGap (o := (528#64, 74)) (by decide))) frame5))

end BtcLean.Impl.ISA.X86.CoreTaproot
