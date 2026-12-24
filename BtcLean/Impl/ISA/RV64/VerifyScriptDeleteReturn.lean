import BtcLean.Impl.ISA.RV64.VerifyScriptDeletePublish
import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteEntry
import BtcLean.Impl.ISA.RV64.VerifyScriptHeld

/-!
  # Any call of FindAndDelete returns the reference result

  Without a match the routine frees its own buffer and leaves the
  caller's object alone. After a match it replaces the caller's object.
  Both paths end in the same checked epilogue.

  Checked claims:
  * remove joins entry, scan, final append, hand-over and return.
  * The caller's object then holds the reference deletion of its bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script
open Spend (codeSlice)
open VerifySequencePool (permissions)
open VerifySequenceFixture (access executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open KeyHash (deleteFrame deleteScratch codeObject codeBuffer codeCount CountRegs DeleteSaved
  ScriptImage HeldCode heldData AtDelete checkFrame deleteReturn StoredCode)
open scoped KeyHash

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {size idx len removed : Nat} {array bits data : Word}
  {script code pattern kept result : List UInt8} {s t z₀ z : State}

/-- The first branch of the exit without a match. -/
theorem releaseResult
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Regs r q size idx len 0) (bound : len ≤ 10000)
    (ptr : 28 < len → readLE m resultObject 8 = resultBuffer) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 536, q, m⟩ (fun t =>
      CountRegs r t.regs 0 ∧ t.mem = m ∧
      (t.pc = coreRV64FindAndDeleteBase + 772 ∨
        t.pc = coreRV64FreePLTBase ∧ t.regs 10 = resultBuffer ∧
          t.regs 1 = coreRV64FindAndDeleteBase + 840)) := by
  obtain ⟨⟨⟨top, gp, tp, _⟩, _, found, _⟩, old⟩ := regs
  have total : codeCount len < 2 ^ 31 := by
    unfold codeCount
    split <;> omega
  rv_window mapped ex
  rw [found, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [old, word_toNat (by omega), show (28 : Word).toNat = 28 from rfl]
  by_cases small : len ≤ 28
  · rw [codeCount, ite_eq_left small, ite_eq_left (by simp; omega)]
    exact ⟨_, .refl, ⟨top, gp, tp, found⟩, rfl, .inl rfl⟩
  rw [codeCount, ite_eq_right small, ite_eq_right (by simp)]
  rv_window mapped ex
  rw [top, show deleteFrame + 72 = resultObject from rfl, ptr (by omega)]
  exact ⟨access (by decide), _, .refl, ⟨top, gp, tp, found⟩, rfl, .inr ⟨rfl, rfl, rfl⟩⟩

/-- After the free the routine jumps to its epilogue. -/
theorem afterFree
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : CountRegs r q 0) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 840, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 772 ∧ CountRegs r t.regs 0 ∧ t.mem = m) := by
  rv_window mapped ex
  exact ⟨_, .refl, rfl, regs, rfl⟩

/-- After the free the routine resumes at the object assignment. -/
theorem afterOld
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Copying r q size idx removed) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 900, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 634 ∧ Copying r t.regs size idx removed ∧
      t.regs 18 = q 18 ∧ t.mem = m) := by
  rv_window mapped ex
  exact ⟨_, .refl, rfl, regs, rfl, rfl⟩

/-- The three regions that a whole call may write. -/
def CutReads (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead deleteScratch 336 a k → DisjointRead resultBuffer 15000 a k →
    DisjointRead codeObject 32 a k → readLE heap a k = readLE m a k

theorem Reads.cut (h : Reads m heap) : CutReads m heap := fun a k x y _ => h a k x y

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The routine stands before its epilogue with the result in place. -/
structure Leaving (script code pattern : List UInt8) (r : Nat → Word) (m₀ : Memory)
    (s : State) : Prop where
  /-- Control is at the guard test. -/
  pc : s.pc = coreRV64FindAndDeleteBase + 772
  /-- The linked image is intact. -/
  image : ScriptImage script s.mem
  /-- The caller's registers can be restored. -/
  saved : DeleteSaved r s.mem
  /-- The registers hold a match count that fits the script limit. -/
  regs : ∃ removed ≤ 10000, CountRegs r s.regs removed
  /-- One of two buffers may hold a long result. -/
  held : ∃ buffer, (buffer = codeBuffer ∨ buffer = resultBuffer) ∧
    HeldCode buffer (findAndDeleteFrom pattern code) s.mem
  /-- All other memory is unchanged. -/
  reads : CutReads m₀ s.mem

/-- Without a match the caller's object already holds the result. -/
theorem Scanned.leave (h : Scanned script code pattern kept data r idx 0 s)
    (whole : kept ++ code.drop idx = findAndDeleteFrom pattern code) (reads : Reads m s.mem) :
    ∃ t, Steps s t ∧ Leaving script code pattern r m t := by
  have ex := executable .findAndDelete (by decide +kernel)
  have limit := h.inputs.code.bound
  have within := h.bound
  have short := h.short
  rw [h.plain rfl, List.take_append_drop] at whole
  obtain ⟨u, path, regs, mem, site⟩ := releaseResult h.inputs.mapped ex h.regs (by omega)
    (fun large => (h.result.external large).1)
  rw [← h.pc] at path
  have done : ∀ {t : State}, t.pc = coreRV64FindAndDeleteBase + 772 → CountRegs r t.regs 0 →
      t.mem = s.mem → Leaving script code pattern r m t := by
    intro t pc regs mem
    exact ⟨pc, mem ▸ h.inputs.image, mem ▸ h.saved, ⟨0, by omega, regs⟩,
      ⟨codeBuffer, .inl rfl, mem ▸ whole ▸ h.inputs.code.held⟩, mem ▸ reads.cut⟩
  rcases site with pc | ⟨pc, arg, link⟩
  · exact ⟨u, .checked path, done pc regs mem⟩
  obtain ⟨v, jump, entry, mem₂, keep⟩ :=
    (mem.symm ▸ h.inputs.image : ScriptImage script u.mem).free h.inputs.size u.regs
  rw [← pc] at jump
  have link₁ : v.regs 1 = coreRV64FindAndDeleteBase + 840 :=
    (keep 1 (by decide) (by decide)).trans link
  have reply : respondDelete v = some ⟨v.regs 1, v.regs, v.mem⟩ := by
    rw [respondDelete, entry, ite_eq_right (by simp (config := {decide := true})),
      ite_eq_right (by simp (config := {decide := true})),
      ite_eq_right (by simp (config := {decide := true})), ite_eq_left]
    exact ⟨rfl, .inl ⟨link₁, (keep 10 (by decide) (by decide)).trans arg⟩⟩
  have heap₂ : v.mem = s.mem := mem₂.trans mem
  have regs₂ : CountRegs r v.regs 0 :=
    ⟨(keep 2 (by decide) (by decide)).trans regs.1,
      (keep 3 (by decide) (by decide)).trans regs.2.1,
      (keep 4 (by decide) (by decide)).trans regs.2.2.1,
      (keep 19 (by decide) (by decide)).trans regs.2.2.2⟩
  obtain ⟨t, tail, pc₃, regs₃, mem₃⟩ :=
    afterFree (heap₂.symm ▸ h.inputs.mapped) ex regs₂
  rw [← link₁] at tail
  exact ⟨t, (Steps.checked (path.trans jump)).trans ((Steps.reply reply).append tail),
    done pc₃ regs₃ (mem₃.trans heap₂)⟩

omit supplied in
/-- The object assignment hands the whole result to the caller. -/
theorem Kept.publish (h : Kept result m) (small : result.length ≤ 10000)
    (version : readLE m (checkFrame + 20) 4 = 0) :
    HeldCode resultBuffer result (publish m (word (codeCount result.length))) := by
  have total : codeCount result.length < 2 ^ 32 := by
    unfold codeCount
    split <;> omega
  have frame := publish_frame m (word (codeCount result.length))
  refine ⟨small, (frame _ _ (away (by decide))).trans version, publish_size m total,
    fun large => (publish_first m _).trans (h.external large).1, ?_⟩
  have bytes := h.bytes
  by_cases inline : result.length ≤ 28
  · rw [resultData, ite_eq_left inline] at bytes
    rw [heldData, ite_eq_left inline]
    apply rangeCopy bytes (by rw [show codeObject.toNat = 30120 from rfl]; omega)
    exact fun i hi => publish_byte m _ (by omega)
  rw [resultData, ite_eq_right inline] at bytes
  rw [heldData, ite_eq_right inline]
  apply bytes.after
  intro i hi
  have place : (resultBuffer + word i).toNat = 0x4800000 + i := by
    rw [BitVec.toNat_add, word_toNat (by omega), show resultBuffer.toNat = 0x4800000 from rfl]
    omega
  apply KeyHash.byte_of_read
  exact frame _ _ (away (by rw [place, show codeObject.toNat = 30120 from rfl]; omega))

/-- After a match the caller's object takes over the local result. -/
theorem Joined.leave (h : Joined script code pattern result data r removed s)
    (whole : result = findAndDeleteFrom pattern code) (few : removed ≤ 10000)
    (reads : Reads m s.mem) : ∃ t, Steps s t ∧ Leaving script code pattern r m t := by
  have ex := executable .findAndDelete (by decide +kernel)
  have limit := h.inputs.code.bound
  have small : result.length ≤ 10000 :=
    (whole ▸ findAndDeleteFrom_length_le pattern code).trans limit
  obtain ⟨i, regs₀⟩ := h.regs
  obtain ⟨u, path, regs, count, mem, site⟩ := releaseOld h.inputs.mapped ex regs₀ limit
    h.inputs.code.count h.inputs.code.pointer
  rw [← h.pc] at path
  have ready : ∃ v i, Steps s v ∧ v.pc = coreRV64FindAndDeleteBase + 634 ∧
      Copying r v.regs code.length i removed ∧ v.regs 18 = s.regs 18 ∧ v.mem = s.mem := by
    rcases site with ⟨_, pc⟩ | ⟨_, pc, arg, link⟩
    · exact ⟨u, i, .checked path, pc, regs, count, mem⟩
    obtain ⟨v, jump, entry, mem₂, keep⟩ :=
      (mem.symm ▸ h.inputs.image : ScriptImage script u.mem).free h.inputs.size u.regs
    rw [← pc] at jump
    have link₁ : v.regs 1 = coreRV64FindAndDeleteBase + 900 :=
      (keep 1 (by decide) (by decide)).trans link
    have reply : respondDelete v = some ⟨v.regs 1, v.regs, v.mem⟩ := by
      rw [respondDelete, entry, ite_eq_right (by simp (config := {decide := true})),
        ite_eq_right (by simp (config := {decide := true})),
        ite_eq_right (by simp (config := {decide := true})), ite_eq_left]
      exact ⟨rfl, .inr (.inl ⟨link₁, (keep 10 (by decide) (by decide)).trans arg⟩)⟩
    have heap₂ : v.mem = s.mem := mem₂.trans mem
    obtain ⟨⟨top, gp, tp, obj⟩, cur, found, stop⟩ := regs
    have regs₂ : Copying r v.regs code.length i removed :=
      ⟨⟨(keep 2 (by decide) (by decide)).trans top, (keep 3 (by decide) (by decide)).trans gp,
        (keep 4 (by decide) (by decide)).trans tp, (keep 24 (by decide) (by decide)).trans obj⟩,
        (keep 8 (by decide) (by decide)).trans cur, (keep 19 (by decide) (by decide)).trans found,
        (keep 23 (by decide) (by decide)).trans stop⟩
    obtain ⟨t, tail, pc₃, regs₃, count₃, mem₃⟩ :=
      afterOld (heap₂.symm ▸ h.inputs.mapped) ex regs₂
    rw [← link₁] at tail
    exact ⟨t, i, (Steps.checked (path.trans jump)).trans ((Steps.reply reply).append tail), pc₃,
      regs₃, (count₃.trans (keep 18 (by decide) (by decide))).trans count, mem₃.trans heap₂⟩
  obtain ⟨v, j, steps, pc, regs, count, mem⟩ := ready
  obtain ⟨t, last, pc₂, regs₂, mem₂⟩ := publishResult (mem.symm ▸ h.inputs.mapped) ex regs
  rw [← pc] at last
  rw [mem, count, h.size] at mem₂
  have frame : Framed s.mem t.mem codeObject 32 := mem₂ ▸ publish_frame _ _
  refine ⟨t, steps.append last, pc₂, ?_, ?_, ⟨removed, few, regs₂⟩,
    ⟨resultBuffer, .inr rfl, ?_⟩, fun a k x y w => (frame a k w).trans (reads a k x y)⟩
  · refine h.inputs.image.after fun a ha => KeyHash.byte_of_read (frame _ _ (away ?_))
    unfold KeyHash.staticByte at ha
    rw [show codeObject.toNat = 30120 from rfl]
    omega
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, b₁, b₂, b₃, b₄, b₅⟩ := h.saved
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      refine (frame _ _ (away (by decide))).trans ?_
      assumption
  rw [mem₂, ← whole]
  exact h.result.publish small h.inputs.code.version

/-- The whole call of the deletion routine, from its linked call to its
checked return into the signature helper. -/
structure Removed (script code pattern : List UInt8) (s t : State) : Prop where
  /-- The path ends in a decoded and checked return. -/
  path : ∃ u, Steps s u ∧ Returns permissions u (· = t)
  /-- Control returns to the next instruction of the actual caller. -/
  pc : t.pc = coreRV64EvalCheckSigBase + 396
  /-- The registers outside the volatile set are restored. -/
  restored : GetOp.Restored s.regs t.regs
  /-- The result register holds a match count that fits the script limit. -/
  count : ∃ removed ≤ 10000, t.regs 10 = word removed
  /-- One of two buffers may hold a long result. -/
  held : ∃ buffer, (buffer = codeBuffer ∨ buffer = resultBuffer) ∧
    HeldCode buffer (findAndDelete code pattern) t.mem
  /-- The linked image is intact. -/
  image : ScriptImage script t.mem
  /-- All other memory is unchanged. -/
  reads : CutReads s.mem t.mem

/-- Every call from the signature helper with a stored script code and
a nonempty pattern leaves the reference deletion in the caller's object. -/
theorem remove (call : AtDelete array z₀ z bits)
    (inputs : Inputs script code pattern data z.mem) :
    ∃ t, Removed script code pattern z t := by
  have ex := executable .findAndDelete (by decide +kernel)
  obtain ⟨s, enter, frame, loop⟩ := enter call inputs
  obtain ⟨t, final, last, count, steps, reads, scanned, joined⟩ :=
    Loop.scan (idx := 0) (n := 0) loop (by omega) (by simp) (by omega) (by simp)
  have whole : final ++ code.drop last = findAndDeleteFrom pattern code := by
    simpa [codeSlice] using joined
  have reads₁ : Reads z.mem t.mem := (Reads.frame frame).trans reads
  have run : Steps z t := (Steps.checked enter).trans steps
  have limit := inputs.code.bound
  have within := scanned.bound
  have few := scanned.few
  have short := scanned.short
  have ending : ∃ w, Steps z w ∧ Leaving script code pattern z.regs z.mem w := by
    by_cases none : count = 0
    · subst none
      obtain ⟨w, tail, done⟩ := scanned.leave whole reads₁
      exact ⟨w, run.trans tail, done⟩
    obtain ⟨u, room, roomy, reads₂⟩ := scanned.room (Nat.pos_of_ne_zero none)
    obtain ⟨v, join, full, reads₃⟩ := roomy.join (by omega) (by omega)
    obtain ⟨w, tail, done⟩ :=
      full.leave whole (by omega) ((reads₁.trans reads₂).trans reads₃)
    exact ⟨w, run.trans (room.trans (join.trans tail)), done⟩
  obtain ⟨w, path, pc, image, saved, ⟨removed, small, regs⟩, held, reads₂⟩ := ending
  have code' := image.mapped inputs.size (imageIndex coreRV64FindAndDeleteBase) rfl
    (by decide +kernel)
  have guard : readLE w.mem 0x6028 8 = 0xc0ffee :=
    (reads₂ _ _ (away (by decide)) (away (by decide)) (away (by decide))).trans inputs.guard
  obtain ⟨pre, u, back, decoded, jump, pc', restored, found, mem⟩ :=
    deleteReturn code' ex regs saved call.live.1 (by rw [call.link]; decide)
      (image.field inputs.size rfl (by decide)) guard
  rw [← pc] at back
  have pos := inputs.count.1
  have same : findAndDelete code pattern = findAndDeleteFrom pattern code :=
    ite_eq_right (List.ne_nil_of_length_pos pos)
  exact ⟨u, ⟨w, path, pre, u, back, decoded, jump, rfl⟩, pc'.trans call.link, restored,
    ⟨removed, small, found⟩, by rw [mem, same]; exact held, mem.symm ▸ image, mem.symm ▸ reads₂⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
