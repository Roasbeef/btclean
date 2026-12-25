import BtcLean.Impl.ISA.ChangesSplit
import BtcLean.Impl.ISA.RV64.CoreEvalLower
import BtcLean.Impl.ISA.RV64.CoreEvalSave
import BtcLean.Impl.ISA.RV64.CoreEvalVectorCopyCode

/-!
  # A call that copies a vector in the frame on RV64

  Checked claims:
  * `Loaded.copyCall`: after the call the frame of OP_TUCK has a second copy
    of the element, and the first one is unchanged. One request for storage
    is used at most.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (Slots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m m0 heap : Memory} {cell old out t back b guard : Word} {E : EvalCall}
  {mine rs : List (Word × Nat)} {k n room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {vs : List Spare} {g r : Nat → Word} {u : State} {post : State → Prop}

/-- What follows the call. -/
def CopyDone (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (old : Word) (room : Nat) (last : List UInt8)
    (out : Word) (cap : Nat) (rows : List StackRow) (vs : List Spare) (bytes : List UInt8)
    (g : Nat → Word) (back : Word) : Prop :=
  ∀ v a, CallSite E.sp g back v →
    Loaded H S base start E mine k v.mem n old room last out cap rows
      (⟨872#64, a, bytes⟩ :: vs) [] → Served p lib post v

/-- The stack pointer of the function. -/
private abbrev copySp (E : EvalCall) : Word := E.sp + 18446744073709551552#64

/-- The frame of the function below that of the handler. -/
private theorem copy_callee (fixed : EvalFixed p H lib S base start cell E) :
    Callee S E (copySp E) 18446744073709547456#64 64 where
  frame := fixed.frame.callee (inner := copySp E) (taken := 64) (low := 4096)
    (by rw [BitVec.add_assoc]; exact (BitVec.add_zero _).symm) (by decide) (by decide) (by decide)
  range := by rw [callRange, BitVec.add_assoc]; rfl
  state := by decide
  spare := by decide
  fit := by decide

/-- The range of the words that the function saves. -/
private def copyKept (E : EvalCall) : Word × Nat := (E.sp + 18446744073709551560#64, 56)

/-- Changes elsewhere keep these words. -/
private theorem saved_changes (saves : Slots m E.sp (copySaved g guard back))
    (keep : Changes rs m heap) (gap : ∀ q ∈ rs, Apart q (copyKept E)) :
    Slots heap E.sp (copySaved g guard back) :=
  saves.changes keep (Clear.apart (r := copyKept E) gap) (by simp [copySaved, copyKept])

/-- The storage functions do not use them. -/
private theorem kept_low (fixed : EvalFixed p H lib S base start cell E) :
    Apart (callRange (copySp E)) (copyKept E) := by
  rw [(copy_callee fixed).range]
  exact SlotsApart.spots (r := (18446744073709547456#64, 4096))
    (s := (18446744073709551560#64, 56)) (by decide)

/-- The new vector is apart from them. -/
private theorem kept_new : Apart (E.sp + 872#64, 24) (copyKept E) :=
  SlotsApart.spots (r := (872#64, 24)) (s := (18446744073709551560#64, 56)) (by decide)

/-- From the last store to the return. -/
private theorem copyEnd (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k m n old room last out cap rows vs
      (scriptBlocks b bytes.length)) (short : bytes.length ≤ 520)
    (free : (872#64, 24) ∉ vs.map Spare.header) (null : bytes.length = 0 ↔ b = 0)
    (first : readLE m (E.sp + 872#64) 8 = b)
    (stop : readLE m (E.sp + 872#64 + 16#64) 8 = b + word bytes.length)
    (data : ShaReply.argument m b (word bytes.length) = bytes)
    (hold : Regs ((15, b) :: (9, word bytes.length) :: copyLive g E.sp cell) r)
    (saves : Slots m E.sp (copySaved g (readLE base cell 8) back)) (even : back.toNat % 2 = 0)
    (top : g 2 = E.sp)
    (next : CopyDone p H lib post S base start E mine k n old room last out cap rows vs bytes g
      back) : Served p lib post ⟨coreRV64VectorCopyBase + 104, r, m⟩ := by
  obtain ⟨w, path, pc, mem, kept⟩ := copyLeave (helpers.work fixed.ses h.stage.work)
    (fixed.frame.room fixed.ses) (fixed.frame.seen fixed.ses h.stage.work) hold even saves top
  have at_ : E.sp + 880#64 = E.sp + 872#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [at_] at mem
  refine .code path (next w b ⟨pc, (kept 2 (by simp)).trans top, fun j own =>
    kept j (List.mem_cons_of_mem _ own)⟩ (h.named fixed (by decide) free ?_ ?_ ?_ ?_ null short
      data)) <;> rw [mem]
  · exact .store (off := 8) (List.mem_singleton_self _) (by decide) rfl _ _
  · rw [X86.StackReads.topSkips _ (by decide)]
    exact first
  · rw [X86.StackReads.eight]
  · rw [X86.StackReads.skip _ _ (by decide)]
    exact stop

/-- From the new block to the return. -/
private theorem copyContents (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k m n old room last out cap rows vs
      (scriptBlocks b bytes.length)) (mem : ⟨720#64, t, bytes⟩ ∈ vs) (short : bytes.length ≤ 520)
    (free : (872#64, 24) ∉ vs.map Spare.header) (null : bytes.length = 0 ↔ b = 0)
    (hold : Regs ((15, b) :: (9, E.sp + 720#64) :: (18, word bytes.length) :: copyLive g E.sp cell)
      r) (saves : Slots m E.sp (copySaved g (readLE base cell 8) back)) (even : back.toNat % 2 = 0)
    (top : g 2 = E.sp)
    (next : CopyDone p H lib post S base start E mine k n old room last out cap rows vs bytes g
      back) : Served p lib post ⟨coreRV64VectorCopyBase + 72, r, m⟩ := by
  have vec := h.vecs _ mem
  have area : Part (copyKept E) S := fixed.frame.slot _ _ (by decide)
  have target : Target E out cap rows vs (E.sp + 872#64) := .inl ⟨872#64, by decide, free, rfl⟩
  have source : Source E out rows vs (E.sp + 720#64) t bytes := .inr ⟨_, mem, rfl, rfl, rfl⟩
  obtain ⟨z, path, memZ, holdZ, rest⟩ := copyHold (helpers.work fixed.ses h.stage.work)
    (fixed.frame.room fixed.ses) hold vec.first (by simpa [BitVec.add_assoc] using vec.last) short
  refine .code path ?_
  have keepZ : Changes [(E.sp + 872#64, 24)] m z.mem := by
    rw [memZ, placed]
    rv_fields
  have h1 := h.target fixed target (keepZ.mono (by simp))
  have saves1 := saved_changes saves keepZ (List.forall_mem_singleton.mpr kept_new)
  obtain ⟨first, stop⟩ : readLE z.mem (E.sp + 872#64) 8 = b ∧
      readLE z.mem (E.sp + 872#64 + 16#64) 8 = b + word bytes.length := by
    rw [memZ, placed]
    constructor <;> rv_norm [BitVec.add_zero]
  obtain ⟨-, -, data, access⟩ := h1.source fixed source short
  obtain ⟨pcZ, rZ, mZ⟩ := z
  dsimp only at *
  have ownBlock (some : bytes.length ≠ 0) : (b, bytes.length) ∈ scriptBlocks b bytes.length := by
    simp [blocks_some some]
  have blockKept (some : bytes.length ≠ 0) : Apart (b, bytes.length) (copyKept E) :=
    (h1.stage.tempAway (List.mem_append_left _ (ownBlock some))).mono_right area
  by_cases few : bytes.length ≤ 1
  · rw [ite_eq_left few] at rest
    obtain ⟨rfl, regsZ⟩ := rest
    by_cases single : bytes.length = 1
    · have none : bytes.length ≠ 0 := by omega
      have own := ownBlock none
      have write : Span p.writable b 1 := by
        have := fixed.ses.writable h1.stage.work (r := (b, bytes.length)) ⟨_,
          List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_append_right _ (List.mem_append_left _ own)))), .refl⟩
        rwa [single] at this
      have byte : Changes [(b, bytes.length)] mZ (storeLE 1 mZ b (readLE mZ t 1)) :=
        .store (off := 0) (List.mem_singleton_self _) (by omega) (by simp) _ _
      obtain ⟨⟨pcW, rW, mW⟩, path, rfl, memW, holdW⟩ := copyFew
        (helpers.work fixed.ses h1.stage.work) holdZ regsZ few fun _ => ⟨⟨Nat.mod_one _, by
          simpa using (access none).1.field 0 1 (by omega)⟩, ⟨Nat.mod_one _, write⟩⟩
      refine .code path ?_
      replace memW := memW.trans (ite_eq_left single)
      dsimp only at memW holdW
      have h2 : Loaded H S base start E mine k mW n old room last out cap rows vs
          (scriptBlocks b bytes.length) := by
        rw [memW]
        rw [blocks_some none] at h1 ⊢
        exact h1.fill fixed (byte.mono (by simp))
      have inside : ∀ r ∈ [(b, bytes.length)], r ∈ spots E.sp callSlots ∨
          r ∈ scriptBlocks b bytes.length := by simp [own]
      have read0 := h1.targetRead fixed target byte inside 0#64 8 (by decide)
      have read16 := h1.targetRead fixed target byte inside 16#64 8 (by decide)
      rw [BitVec.add_zero] at read0
      rw [← memW] at byte read0 read16
      exact copyEnd helpers fixed h2 short free null (read0.trans first) (read16.trans stop)
        (memW ▸ copied_byte single data) holdW
        (saved_changes saves1 byte (List.forall_mem_singleton.mpr (blockKept none))) even top next
    · obtain ⟨⟨pcW, rW, mW⟩, path, rfl, memW, holdW⟩ := copyFew
        (helpers.work fixed.ses h1.stage.work) holdZ regsZ few fun one => absurd one single
      refine .code path ?_
      replace memW := memW.trans (ite_eq_right single)
      dsimp only at memW holdW
      subst memW
      have nil : bytes = [] := List.length_eq_zero_iff.mp (by omega)
      exact copyEnd helpers fixed h1 short free null first stop
        (by simp [nil, ShaReply.argument, word]) holdW saves1 even top next
  · rw [ite_eq_right few] at rest
    obtain ⟨rfl, link, x9, x10, x11, x12⟩ := rest
    have none : bytes.length ≠ 0 := by omega
    obtain ⟨read, away⟩ := access none
    have h1' := h1
    rw [blocks_some none] at h1'
    refine h1'.moveBelow (copy_callee fixed) fixed ⟨rfl, rfl, link, holdZ _ List.mem_cons_self,
      fun _ _ => rfl⟩ (by decide) (by omega) x10 x11 x12 read away
      fun w site x10W keepW same h2 => ?_
    have clear : ∀ q ∈ [(b, bytes.length), callRange (copySp E)],
        Apart q (E.sp + 872#64, 24) := by
      refine List.forall_mem_cons.mpr ⟨(h1.stage.tempAway (List.mem_append_left _
        (ownBlock none))).mono_right (fixed.frame.slot _ 24 (by decide)),
        List.forall_mem_singleton.mpr ?_⟩
      rw [(copy_callee fixed).range]
      exact ((copy_callee fixed).spare (872#64, 24) (by decide)).spots
    have header (o : Word) (fit : o.toNat + 8 ≤ 24) :
        readLE w.mem (E.sp + 872#64 + o) 8 = readLE mZ (E.sp + 872#64 + o) 8 :=
      keepW.read (Clear.apart (r := (E.sp + 872#64 + o, 8)) fun q own =>
        (clear q own).mono_right (Part.at_ (s := (E.sp + 872#64, 24)) o 8 fit))
    have read0 := header 0#64 (by decide)
    rw [BitVec.add_zero] at read0
    obtain ⟨⟨pcY, rY, mY⟩, path, rfl, rfl, holdY⟩ := copyBack (g := g) (cell := cell)
      (sp := E.sp) (len := bytes.length) (r := w.regs) (helpers.work fixed.ses h2.stage.work)
      (by
        simp only [Regs, copyLive, List.forall_mem_cons] at holdZ ⊢
        obtain ⟨k3, k4, k8, k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ :=
          saved_all.mp site.kept
        simp [site.top, *]) x10W
    rw [← site.pc] at path
    refine .code path ?_
    exact copyEnd helpers fixed (by rw [blocks_some none]; exact h2) short free null
      (read0.trans first) ((header 16#64 (by decide)).trans stop) (same.trans data) holdY
      (saved_changes saves1 keepW (List.forall_mem_cons.mpr ⟨blockKept none,
        List.forall_mem_singleton.mpr (kept_low fixed)⟩)) even top next

/-- A call copies the first vector of OP_TUCK to the slot of the second one. -/
theorem Loaded.copyCall (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine (k + 1) u.mem n old room last out cap rows vs [])
    (mem : ⟨720#64, t, bytes⟩ ∈ vs) (short : bytes.length ≤ 520)
    (free : (872#64, 24) ∉ vs.map Spare.header)
    (call : Calling E.sp g m0 coreRV64VectorCopyBase back u) (even : back.toNat % 2 = 0)
    (dst : u.regs 10 = E.sp + 872#64) (src : u.regs 11 = E.sp + 720#64)
    (next : CopyDone p H lib post S base start E mine k n old room last out cap rows vs bytes g
      back) : Served p lib post u := by
  have vec := h.vecs _ mem
  have area : Part (copyKept E) S := fixed.frame.slot _ _ (by decide)
  have target : Target E out cap rows vs (E.sp + 872#64) := .inl ⟨872#64, by decide, free, rfl⟩
  have next' : CopyDone p H lib post S base start E mine k n old room last out cap rows vs bytes
      u.regs back := fun v a site rest => next v a ⟨site.pc, site.top,
    fun j own => (site.kept j own).trans (call.kept j own)⟩ rest
  obtain ⟨z, path, keep, saves, hold, rest⟩ := copyEnter (r := u.regs)
    (helpers.work fixed.ses h.stage.work) (fixed.frame.room fixed.ses)
    (fixed.frame.seen fixed.ses h.stage.work) call.top dst src call.link vec.first
    (by simpa [BitVec.add_assoc] using vec.last) short
  rw [← call.pc] at path
  refine .code path ?_
  have h1 := h.target fixed target (keep.parts (List.forall_mem_cons.mpr
    ⟨⟨_, List.mem_cons_self, .refl⟩, List.forall_mem_singleton.mpr
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .offsets (by decide)⟩⟩))
  obtain ⟨pcZ, rZ, mZ⟩ := z
  dsimp only at *
  by_cases none : bytes.length = 0
  · rw [ite_eq_left none] at rest
    obtain ⟨rfl, r15⟩ := rest
    refine copyContents (b := 0) helpers fixed ?_ mem short free (by simp [none])
      (List.forall_mem_cons.mpr ⟨r15, hold⟩) saves even call.top next'
    rw [none, scriptBlocks_none]
    exact h1.fewer
  · rw [ite_eq_right none] at rest
    obtain ⟨rfl, link, r10⟩ := rest
    simp only [Regs, List.forall_mem_cons] at hold
    refine h1.askBelow (copy_callee fixed) fixed ⟨rfl, rfl, link, hold.2.2 _ List.mem_cons_self,
      fun _ _ => rfl⟩ (by decide) r10 (by omega) (by unfold heapLimit; omega)
      fun v site nonnull keepV h2 => ?_
    have saves2 : Slots v.mem E.sp (copySaved u.regs (readLE base cell 8) back) :=
      saves.keeps keepV (h1.stage.work.owned (r := copyKept E) ⟨S, List.mem_cons_self, area⟩)
        (Clear.apart (r := copyKept E) (List.forall_mem_singleton.mpr (kept_low fixed)))
        (by simp [copySaved, copyKept])
    obtain ⟨-, path, rfl⟩ := copyTaken (r := v.regs) (helpers.work fixed.ses h2.stage.work)
    rw [← site.pc] at path
    rw [← blocks_some none] at h2
    refine .code path (copyContents (b := v.regs 10) helpers fixed h2 mem short free
      ⟨fun eq => absurd eq none, fun eq => absurd eq nonnull⟩ ?_ saves2 even call.top next')
    simp only [Regs, copyLive, List.forall_mem_cons] at hold ⊢
    obtain ⟨k3, k4, k8, k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ :=
      saved_all.mp site.kept
    simp [put_apply, site.top, *]

end BtcLean.Impl.ISA.RV64.CoreEval
