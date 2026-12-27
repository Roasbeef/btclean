import BtcLean.Impl.ISA.RV64.CoreProgramCopyCode
import BtcLean.Impl.ISA.RV64.CoreProgramStart

/-!
  # The copy of the witness script on RV64

  The last witness item is the script. Core copies it into a script object.
  A script of up to 28 bytes stays in the object, and a longer one gets a
  block.

  Checked claims:
  * The temporary object holds the bytes of the last item.
  * The copy costs at most one storage request.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreScriptHash (VerifySite headRegs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {src q a : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k n cap : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {code : List UInt8}

/-- The variables during the copy. The script object is still empty. -/
def ProgramCall.empty (C : ProgramCall) : List (Word × Nat × Word) :=
  (180#64, 4, 0) :: C.cells

/-- They lie above the stack of the storage calls. -/
private theorem empty_clear : Clearance programShape C.empty := by
  simp only [Clearance, ProgramCall.empty, ProgramCall.cells, cellSlots, List.map_cons,
    List.map_nil]
  decide

/-- The object for the copy has slots of its own. -/
private theorem temp_apart : ∀ o ∈ [((184#64 : Word), 32), (212#64, 4), (184#64, 28)],
    ∀ z ∈ cellSlots C.empty, SlotsApart o z := by
  simp only [ProgramCall.empty, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The registers before the bytes are copied from `a` to `q`. -/
structure CopySite (C : ProgramCall) (src q a : Word) (n cap l : Nat) (u : State) : Prop where
  /-- The registers of the copy. -/
  site : VerifySite (C.copying src n a l) (programEntry + 484) u
  /-- The place of the copy. -/
  into : u.regs 10 = q
  /-- The size field of the copy. -/
  field : u.regs 24 = word (sizeField cap l)
  /-- A short copy is inline. A longer one has a block. -/
  form : (l ≤ 28 ∧ q = C.sp + 184#64 ∧ cap = 0) ∨ (28 < cap ∧ cap = l ∧
    readLE u.mem (C.sp + 184#64) 8 = q ∧ readLE u.mem (C.sp + 192#64) 4 = word cap)

/-- The bytes are copied and the size is stored. -/
private theorem copyBytes (world : ProgramSetting p H lib S base start C)
    (at_ : CopySite C src q a n cap code.length u)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.empty
      (scriptBlocks q cap))
    (small : code.length ≤ 4000000) (read : Span p.readable a code.length)
    (data : ShaReply.argument u.mem a (word code.length) = code)
    (own : H.Owned base a code.length) (away : Apart S (a, code.length))
    (next : ∀ v, VerifySite (C.main src n) (programEntry + 530) v →
      HeapScript v.mem (C.sp + 184#64) q cap code →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.empty
        (scriptBlocks q cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have object : Part (C.sp + 184#64, 32) S :=
    fixed.stacked (os := [(184#64, 32)]) (by decide) _ (by simp [spots])
  have place : (code.length ≤ 28 ∧ q = C.sp + 184#64 ∧ cap = 0) ∨
      (28 < cap ∧ cap = code.length ∧ (q, code.length) ∈ scriptBlocks q cap) := by
    rcases at_.form with inline | ⟨some, rfl, -⟩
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
      (gap : SlotsApart (184#64, 28) (o, w)) : Apart (q, code.length) (C.sp + o, w) := by
    rcases place with ⟨short, rfl, -⟩ | ⟨-, -, mem⟩
    · exact (SlotsApart.spots (r := (184#64, 28)) (s := (o, w)) gap).mono (.head short)
    · exact (h.away (fixed.stacked fit _ (by simp [spots])) _ mem).symm
  obtain ⟨⟨pc, regs⟩, into, field, form⟩ := at_
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, regsT, copied⟩ := itemFill linked fixed.room regs into small
    (h.cells _ List.mem_cons_self) read write apart.reads (miss (by decide) (by decide))
  rw [field] at copied
  -- The state after the store of the size.
  have h1 := h.store (rs := []) (os := [(212#64, 4)]) fixed
    (show Changes ([] ++ spots C.sp [(212#64, 4)]) m (storeLE 4 m (C.sp + 212#64)
      (word (sizeField cap code.length))) from X86.StackReads.spot .refl _ (by decide)) (by simp)
    (by decide) (List.forall_mem_singleton.mpr (temp_apart _ (by simp))) empty_clear.fits
  have low : ((word (sizeField cap code.length)).truncate 32).zeroExtend 64 =
      word (sizeField cap code.length) := by
    refine X86.Counts.low ?_
    unfold sizeField
    split <;> omega
  have sizeT : readLE t.mem (C.sp + 184#64 + 28#64) 4 = word (sizeField cap code.length) := by
    rw [BitVec.add_assoc]
    exact (copied.changes.read (.single (miss (o := 212#64) (w := 4) (by decide)
      (by decide)).reads)).trans ((X86.StackReads.four ..).trans low)
  have dataT : ShaReply.argument t.mem q (word code.length) = code := by
    refine (copied.argument (by omega)).trans ((Changes.argument (storeLE_changes (n := 4))
      ?_).trans data)
    rw [X86.Counts.value (by omega)]
    refine .single ((away.mono ?_).reads)
    exact fixed.stacked (os := [(212#64, 4)]) (by decide) _ (by simp [spots])
  refine .code path (next t ⟨pcT, regsT⟩ ?_ ?_)
  · rcases form with ⟨short, rfl, rfl⟩ | ⟨some, rfl, ptr, room⟩
    · exact ⟨.inl ⟨short, rfl, rfl, sizeT⟩, dataT⟩
    · have far {o : Word} {w : Nat} (fit : programShape.Fits [(o, w)]) :
          Clear [(q, code.length)] (C.sp + o) w :=
        .single (h.away (fixed.stacked fit (C.sp + o, w) (by simp [spots])) _ (by
          simp [scriptBlocks_some some])).symm.reads
      refine ⟨.inr ⟨some, sizeT.trans (by rw [sizeField, ite_eq_right (by omega)]), ?_, ?_, le_rfl,
        by omega⟩, dataT⟩
      · refine (copied.changes.read (far (by decide))).trans ?_
        rv_norm [ptr]
      · rw [BitVec.add_assoc]
        refine (copied.changes.read (far (by decide))).trans ?_
        rv_norm [room]
  · rcases place with ⟨short, rfl, rfl⟩ | ⟨some, rfl, mem⟩
    · have wide : Changes ([] ++ spots C.sp [(184#64, 28)]) (storeLE 4 m (C.sp + 212#64)
          (word (sizeField 0 code.length))) t.mem := copied.changes.parts
        (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, .head short⟩)
      exact h1.store (rs := []) (os := [(184#64, 28)]) fixed wide (by simp) (by decide)
        (List.forall_mem_singleton.mpr (temp_apart _ (by simp))) empty_clear.fits
    · exact h1.store (rs := [(q, code.length)]) (os := []) fixed (by simpa [spots] using
        copied.changes) (List.forall_mem_singleton.mpr ⟨_, List.mem_append_right _ mem, .refl⟩)
        (by simp [FrameShape.Fits]) (by simp) empty_clear.fits

/-- The last witness item is copied into a local object. -/
theorem programCopy (world : ProgramSetting p H lib S base start C)
    (input : RowsInput H p.readable S base src rows) (last : n < rows.length)
    (count : rows.length = n + 1)
    (site : VerifySite (C.main src rows.length) (programEntry + 418) u)
    (script : HeapScript u.mem (C.sp + 152#64) (C.sp + 152#64) 0 [])
    (h : FrameState H S base start programShape C.sp C.rest mine
      (k + units rows[n].bytes.length) u.mem C.cells [])
    (next : ∀ v q cap, VerifySite (C.main src rows.length) (programEntry + 530) v →
      HeapScript v.mem (C.sp + 184#64) q cap rows[n].bytes →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.empty
        (scriptBlocks q cap) → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have now := input.now h.work last
  have small := now.small
  have mem := List.getElem_mem last
  have h0 : FrameState H S base start programShape C.sp C.rest mine
      (k + units rows[n].bytes.length) u.mem C.empty [] :=
    { h with cells := List.forall_mem_cons.mpr ⟨by
        have := script.field
        rwa [BitVec.add_assoc] at this, h.cells⟩ }
  have away : Apart (C.sp - BitVec.ofNat 64 67696, 67696 + 800) (src + word (24 * n), 24) := by
    refine (input.away.mono fixed.frame.inside).mono_right (Part.at_ (s := (src,
      24 * rows.length)) _ 24 ?_)
    rw [X86.Counts.value (by have := input.few; omega)]
    dsimp only
    omega
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, keep, r24, held, rest⟩ := lastItem linked fixed.room (count ▸ regs) now.read
    now.even away.reads now.first now.last small
  rw [← count] at held
  have h1 := h0.store (rs := []) (os := tempSlot) fixed keep (by simp) (by decide)
    (fun o mem => temp_apart o (by simp [tempSlot] at mem ⊢; tauto)) empty_clear.fits
  refine .code path ?_
  by_cases short : rows[n].bytes.length ≤ 28
  · rw [ite_eq_left short] at rest
    have linked := world.linked.work fixed.ses h1.work
    obtain ⟨pcU, r', m'⟩ := t
    dsimp only at *
    subst rest
    obtain ⟨w, path, pcW, into, size, regsW, same⟩ := itemInline linked held
    have h2 := h1.fewer
    rw [← same] at h2
    exact .code path (copyBytes (cap := 0) world ⟨⟨pcW, regsW⟩, into, size,
      .inl ⟨short, rfl, rfl⟩⟩ h2 small now.source (input.now h2.work last).data
      (input.rowOwned _ mem) (input.rowAway _ mem) fun v => next v _ _)
  · rw [ite_eq_right short] at rest
    obtain ⟨pcT, link, size⟩ := rest
    refine h1.requestLarge fixed empty_clear ⟨pcT, rfl, link,
      (groundRegs (headRegs (headRegs (headRegs held)))).1, fun _ _ => rfl⟩ (by decide) size
      (by omega) (by unfold largeLimit; omega) fun v site some _ _ h3 => ?_
    have regs := returnRegs held site askingOwn
    have linked := world.linked.work fixed.ses h3.work
    obtain ⟨pcV, r', m'⟩ := v
    obtain ⟨pc, -, -⟩ := site
    dsimp only at *
    subst pc
    have large : 28 < rows[n].bytes.length := by omega
    obtain ⟨w, path, pcW, into, sizeW, regsW, keep, cells⟩ := itemGranted linked fixed.room regs
      some large small
    have h4 := h3.store (rs := []) (os := tempSlot) fixed keep (by simp) (by decide)
      (fun o mem => temp_apart o (by simp [tempSlot] at mem ⊢; tauto)) empty_clear.fits
    rw [← scriptBlocks_some large] at h4
    exact .code path (copyBytes (code := rows[n].bytes) world ⟨⟨pcW, regsW⟩, into,
      sizeW.trans (by rw [sizeField, ite_eq_right (by omega)]),
      .inr ⟨large, rfl, cells _ List.mem_cons_self, cells (192#64, 4, word rows[n].bytes.length)
        (by simp)⟩⟩ h4 small now.source (input.now h4.work last).data (input.rowOwned _ mem)
      (input.rowAway _ mem) fun v => next v _ _)

end BtcLean.Impl.ISA.RV64.CoreWitness
