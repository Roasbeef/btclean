import BtcLean.Impl.ISA.RV64.CoreProgramCopy
import BtcLean.Impl.ISA.RV64.CoreTaprootCommit
import BtcLean.Impl.ISA.RV64.CoreTaprootLeaf
import BtcLean.Impl.ISA.RV64.CoreTapscriptCopyCode

/-!
  # The copy of a tapscript inside RV64 VerifyWitnessProgram

  Checked claims:
  * The temporary object holds the bytes of the tapscript. A script of more
    than 28 bytes takes one request.
  * The execution data and the variables stay.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (VerifySite)
open CoreSpend hiding Linked
open CoreWitness
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {vec src a q : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k n c cap : Nat} {rows : List StackRow} {script : StackRow}
  {u : State} {post : State → Prop} {annex : Option (List UInt8)} {code whole : List UInt8}

/-- The variables lie above the stack of the calls. -/
theorem leaf_clear : Clearance programShape (leafCells C) := by
  simp only [Clearance, leafCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The slots of the copy avoid the variables. -/
private theorem copy_apart : ∀ o ∈ tapSlot ++ [(372#64, 4), (344#64, 28)],
    ∀ z ∈ cellSlots (leafCells C), SlotsApart o z := by
  simp only [tapSlot, leafCells, List.cons_append, List.nil_append, ProgramCall.cells, cellSlots,
    List.map_cons, List.map_nil]
  decide

/-- The bytes are copied into the object or its block. -/
private theorem copyFill (world : ProgramSetting p H lib S base start C)
    (site : VerifySite (C.filling vec src c (a + word code.length)) (programEntry + 1612) u)
    (r14 : u.regs 14 = a) (r15 : u.regs 15 = q)
    (size : readLE u.mem (C.sp + 372#64) 4 = word (sizeField cap code.length))
    (form : (code.length ≤ 28 ∧ q = C.sp + 344#64 ∧ cap = 0) ∨ (28 < cap ∧ cap = code.length ∧
      readLE u.mem (C.sp + 344#64) 8 = q ∧ readLE u.mem (C.sp + 352#64) 4 = word cap))
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem (leafCells C)
      (scriptBlocks q cap)) (exec : TapData u.mem C.sp annex whole)
    (small : code.length ≤ 4000000) (read : Span p.readable a code.length)
    (data : ShaReply.argument u.mem a (word code.length) = code)
    (own : H.Owned base a code.length) (away : Apart S (a, code.length))
    (next : ∀ v, VerifySite (C.running vec src c) (programEntry + 1634) v →
      HeapScript v.mem (C.sp + 344#64) q cap code → TapData v.mem C.sp annex whole →
      FrameState H S base start programShape C.sp C.rest mine k v.mem (leafCells C)
        (scriptBlocks q cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have object : Part (C.sp + 344#64, 32) S :=
    fixed.stacked (os := [(344#64, 32)]) (by decide) _ (by simp [spots])
  have place : (code.length ≤ 28 ∧ q = C.sp + 344#64 ∧ cap = 0) ∨
      (28 < cap ∧ cap = code.length ∧ (q, code.length) ∈ scriptBlocks q cap) := by
    rcases form with inline | ⟨some, rfl, -⟩
    · exact .inl inline
    · exact .inr ⟨some, rfl, by simp [scriptBlocks_some some]⟩
  have inside : ∃ b ∈ S :: (scriptBlocks q cap ++ mine), Part (q, code.length) b := by
    rcases place with ⟨short, rfl, -⟩ | ⟨-, -, mem⟩
    · exact ⟨S, List.mem_cons_self, Part.trans (.head (by omega)) object⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ mem), .refl⟩
  have write : Span p.writable q code.length :=
    fixed.ses.writable h.work (r := (q, code.length)) inside
  have apart : Apart (q, code.length) (a, code.length) := by
    rcases place with ⟨short, rfl, -⟩ | ⟨-, -, mem⟩
    · exact away.mono (Part.trans (.head (by omega)) object)
    · exact h.work.foreign (r := (a, code.length)) own (List.mem_append_left _ mem)
  have miss {o : Word} {w : Nat} (fit : programShape.Fits [(o, w)])
      (gap : SlotsApart (344#64, 28) (o, w)) : Apart (q, code.length) (C.sp + o, w) := by
    rcases place with ⟨short, rfl, -⟩ | ⟨-, -, mem⟩
    · exact (SlotsApart.spots (r := (344#64, 28)) (s := (o, w)) gap).mono (.head short)
    · exact (h.away (fixed.stacked fit _ (by simp [spots])) _ mem).symm
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, regsT, copied⟩ := tapLoop linked regs r14 r15 small read write apart.reads
  have sizeT : readLE t.mem (C.sp + 344#64 + 28#64) 4 = word (sizeField cap code.length) := by
    rw [BitVec.add_assoc]
    exact (copied.changes.read (.single (miss (o := 372#64) (w := 4) (by decide)
      (by decide)).reads)).trans size
  have dataT : ShaReply.argument t.mem q (word code.length) = code :=
    (copied.argument (by omega)).trans data
  refine .code path (next t ⟨pcT, regsT⟩ ?_
    (exec.keep copied.changes (.single (miss (o := 552#64) (w := 74) (by decide)
      (by decide)).reads)) ?_)
  · rcases form with ⟨short, rfl, rfl⟩ | ⟨some, rfl, ptr, room⟩
    · exact ⟨.inl ⟨short, rfl, rfl, sizeT⟩, dataT⟩
    · have far {o : Word} {w : Nat} (fit : programShape.Fits [(o, w)]) :
          Clear [(q, code.length)] (C.sp + o) w :=
        .single (h.away (fixed.stacked fit (C.sp + o, w) (by simp [spots])) _ (by
          simp [scriptBlocks_some some])).symm.reads
      refine ⟨.inr ⟨some, sizeT.trans (by rw [sizeField, ite_eq_right (by omega)]),
        (copied.changes.read (far (by decide))).trans ptr, ?_, le_rfl, by omega⟩, dataT⟩
      rw [BitVec.add_assoc]
      exact (copied.changes.read (far (by decide))).trans room
  · rcases place with ⟨short, rfl, rfl⟩ | ⟨some, rfl, mem⟩
    · have wide : Changes ([] ++ spots C.sp [(344#64, 28)]) m t.mem := copied.changes.parts
        (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, .head short⟩)
      exact h.store (rs := []) (os := [(344#64, 28)]) fixed wide (by simp) (by decide)
        (List.forall_mem_singleton.mpr (copy_apart _ (by simp))) leaf_clear.fits
    · exact h.store (rs := [(q, code.length)]) (os := []) fixed (by simpa [spots] using
        copied.changes) (List.forall_mem_singleton.mpr ⟨_, List.mem_append_right _ mem, .refl⟩)
        (by simp [FrameShape.Fits]) (by simp) leaf_clear.fits

/-- The tapscript goes into the temporary object at offset 344. -/
theorem tapCopy (world : ProgramSetting p H lib S base start C)
    (input : RowsInput H p.readable S base src rows) (scriptAt : rows[n]? = some script)
    (h : Leaf p H S base start vec src C mine (k + units script.bytes.length) n annex
      script.bytes u)
    (next : ∀ v q cap, VerifySite (C.running vec src (n + 2)) (programEntry + 1634) v →
      HeapScript v.mem (C.sp + 344#64) q cap script.bytes → TapData v.mem C.sp annex script.bytes →
      FrameState H S base start programShape C.sp C.rest mine k v.mem (leafCells C)
        (scriptBlocks q cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  obtain ⟨site, data, h0⟩ := h
  have linked := world.linked.work fixed.ses h0.work
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp scriptAt
  have mem := List.getElem_mem lt
  have now := input.now h0.work lt
  have small := now.small
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, keep, held, rest⟩ := tapOpen linked fixed.room regs
    (by simpa using now.read.field 0 16 (by decide)) now.even (rowFar fixed input lt) now.first
    now.last small
  have h1 := h0.store (rs := []) (os := tapSlot) fixed keep (by simp) (by decide)
    (fun o mem => copy_apart o (List.mem_append_left _ mem)) leaf_clear.fits
  have data1 := data.keep keep (slotClear (o := 552#64) (by decide))
  have low (l : Nat) (fit : l < 2 ^ 32) : ((word l).truncate 32).zeroExtend 64 = word l :=
    X86.Counts.low fit
  refine .code path ?_
  by_cases short : rows[n].bytes.length ≤ 28
  · rw [ite_eq_left short] at rest
    have linked := world.linked.work fixed.ses h1.work
    obtain ⟨pcU, r', m'⟩ := t
    dsimp only at *
    subst rest
    obtain ⟨w, path, pcW, regsW, r14, r15, same⟩ := tapInline linked fixed.room held
    have keep : Changes ([] ++ spots C.sp [(372#64, 4)]) m' w.mem := by
      rw [same]
      exact X86.StackReads.spot .refl _ (by decide)
    have h2 := (h1.store (rs := []) (os := [(372#64, 4)]) fixed keep (by simp) (by decide)
      (List.forall_mem_singleton.mpr (copy_apart _ (by simp))) leaf_clear.fits).fewer
    refine .code path (copyFill (cap := 0) world ⟨pcW, regsW⟩ r14 r15 ?_ (.inl ⟨short, rfl, rfl⟩)
      h2 (data1.keep keep (slotClear (o := 552#64) (by decide))) small now.source
      (input.now h2.work lt).data (input.rowOwned _ mem) (input.rowAway _ mem) fun v => next v _ _)
    rw [same]
    exact (X86.StackReads.four ..).trans (low _ (by omega))
  · rw [ite_eq_right short] at rest
    obtain ⟨pcT, link, size⟩ := rest
    refine h1.requestLarge fixed leaf_clear ⟨pcT, rfl, link, held (2, _) (by
      simp [ProgramCall.fetching, ProgramCall.running, ProgramCall.live]), fun _ _ => rfl⟩
      (by decide) size (by omega) (by unfold largeLimit; omega) fun v site some _ held3 h3 => ?_
    have regs := returnRegs held site fetchingOwn
    have linked := world.linked.work fixed.ses h3.work
    have data3 := data1.held held3 (h1.work.owned (r := (C.sp + 552#64, 74))
      ⟨S, List.mem_cons_self, fixed.stacked (os := [(552#64, 74)]) (by decide) _
        (by simp [spots])⟩) (slotClear (o := 552#64) (by decide))
    obtain ⟨pcV, r', m'⟩ := v
    obtain ⟨pc, -, -⟩ := site
    dsimp only at *
    subst pc
    have large : 28 < rows[n].bytes.length := by omega
    obtain ⟨w, path, pcW, regsW, r14, r15, keep, cells⟩ := tapGranted linked fixed.room regs
      some large small
    have h4 := h3.store (rs := []) (os := tapSlot) fixed keep (by simp) (by decide)
      (fun o mem => copy_apart o (List.mem_append_left _ mem)) leaf_clear.fits
    rw [← scriptBlocks_some large] at h4
    have size4 : readLE w.mem (C.sp + 372#64) 4 =
        word (sizeField rows[n].bytes.length rows[n].bytes.length) := by
      rw [sizeField, ite_eq_right (by omega)]
      exact cells (372#64, 4, word (rows[n].bytes.length + 29)) (by simp)
    have ptr4 : readLE w.mem (C.sp + 344#64) 8 = r' 10 := cells _ List.mem_cons_self
    have room4 : readLE w.mem (C.sp + 352#64) 4 = word rows[n].bytes.length :=
      cells (352#64, 4, word rows[n].bytes.length) (by simp)
    exact .code path (copyFill (code := rows[n].bytes) (cap := rows[n].bytes.length) world
      ⟨pcW, regsW⟩ r14 r15 size4 (.inr ⟨large, rfl, ptr4, room4⟩) h4
      (data3.keep keep (slotClear (o := 552#64) (by decide))) small now.source
      (input.now h4.work lt).data (input.rowOwned _ mem) (input.rowAway _ mem)
      fun v => next v _ _)

end BtcLean.Impl.ISA.RV64.CoreTaproot
