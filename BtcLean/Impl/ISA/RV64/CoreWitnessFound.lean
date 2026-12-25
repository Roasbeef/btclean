import BtcLean.Impl.ISA.RV64.CoreProgramMatch
import BtcLean.Impl.ISA.RV64.CoreScriptHashLock
import BtcLean.Impl.ISA.RV64.CoreWitnessLeave

/-!
  # VerifyScript finds a witness program on RV64

  With the witness flag set, VerifyScript asks IsWitnessProgram for the
  version and the bytes of the program. The bytes are in a new block, and
  its bounds are in the frame.

  Checked claims:
  * The version and the bytes are those of the reference function.
  * The two script stacks do not change.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {out out' new : Word} {R : VerifyCall}
  {mine temp more rs os : List (Word × Nat)} {k j l cap cap' version : Nat}
  {rows rows' : List StackRow} {vals news : List (Word × Nat × Word)} {program : List UInt8}
  {names : List (Word × Nat)} {u : State} {post : State → Prop}

/-- A callee that works in the frame and at the status word may add
temporary blocks or remove them. -/
theorem VerifyStage.called
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) (trail : HeapTrail H rs m heap names)
    (gap : ∀ r ∈ rs, ∀ z ∈ spots R.sp vectorSlots, Apart r z)
    (inside : ∀ r ∈ rs, ∃ q ∈ R.ranges, Part r q) (cells : Cells heap R.sp news)
    (work : HeapWork H S base heap (verifyBlocks out cap rows out' cap' rows' more ++ mine) j)
    (listed : ∀ b ∈ more, b ∈ names ∨ b ∈ temp) :
    VerifyStage H S base start R mine j heap news out cap rows out' cap' rows' more := by
  have inner (r : Word × Nat) (mem : r ∈ rs) : Part r S := by
    obtain ⟨q, own, part⟩ := inside r mem
    simp only [VerifyCall.ranges, List.mem_cons, List.not_mem_nil, or_false] at own
    rcases own with rfl | rfl
    · exact part.trans fixed.frame.inside
    · exact part.trans fixed.errInside
  obtain ⟨old, first, own⟩ := h.trail
  refine h.after fixed trail.keeps gap (fun r mem b mem' => h.away (inner r mem) b ?_) cells work
    ⟨names ++ old, first.trans trail fun q mem => ?_, fun b mem => ?_⟩
  · rw [verifyBlocks, ← List.append_assoc]
    exact List.mem_append_left _ mem'
  · obtain ⟨r, mem, part⟩ := inside q mem
    exact ⟨r, List.mem_append_left _ mem, part⟩
  · rw [verifyBlocks, ← List.append_assoc] at mem
    rcases List.mem_append.mp mem with mem | mem
    · refine List.mem_append_right _ (own b ?_)
      rw [verifyBlocks, ← List.append_assoc]
      exact List.mem_append_left _ mem
    · rcases listed b mem with mem | mem
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ (own b (List.mem_append_right _
          (List.mem_append_right _ mem)))

/-- The place of the temporary block in the list does not matter. -/
theorem temporary_first {b : Word × Nat} :
    (verifyBlocks out cap rows out' cap' rows' (b :: temp)).Perm
      (b :: verifyBlocks out cap rows out' cap' rows' temp) := by
  unfold verifyBlocks
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_middle

/-- The variables after a match. The last list has those from before. -/
def foundCells (R : VerifyCall) (version : Nat) (new : Word) (l : Nat) :
    List (Word × Nat × Word) :=
  (52#64, 4, word version) :: (104#64, 8, new) :: (112#64, 8, new + word l) ::
    (120#64, 8, new + word l) :: (0#64, 8, R.sp + 104#64) :: mainCells R

/-- Their slots. -/
theorem found_slots : cellSlots (foundCells R version new l) = [((52#64 : Word), 4), (104#64, 8),
    (112#64, 8), (120#64, 8), (0#64, 8), (8#64, 8), (600#64, 8), (616#64, 8), (624#64, 8),
    (632#64, 8), (640#64, 8), (648#64, 8), (656#64, 8), (664#64, 8), (672#64, 8), (680#64, 8),
    (688#64, 8), (696#64, 8), (704#64, 8), (712#64, 8)] := rfl

/-- The variables before the call. -/
private abbrev seekCells (R : VerifyCall) : List (Word × Nat × Word) :=
  (0#64, 8, R.sp + 104#64) :: (104#64, 8, 0) :: mainCells R

/-- The function reaches the call of IsWitnessProgram. -/
private theorem seekProgram (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (mainCells R) out cap rows out' cap' rows' temp)
    (site : VerifySite R.tested (verifyEntry + 646) u) (on : witnessFlag R.flags ≠ 0) :
    ∃ t, CheckedTrace p u t ∧ t.pc = programEntry ∧ t.regs 1 = verifyEntry + 1062 ∧
      Regs R.ruled t.regs ∧ t.regs 10 = R.lock ∧ t.regs 11 = R.sp + 52#64 ∧
      t.regs 12 = R.sp + 104#64 ∧
      VerifyStage H S base start R mine k t.mem (seekCells R) out cap rows out' cap' rows'
        temp := by
  have room := fixed.frame.room fixed.ses
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 646 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pcT, regsT, keep, cells⟩ := testStart (fixed.linked.work fixed.ses h.work) room
    hold
  have h1 := h.changes (news := (104#64, 8, 0) :: mainCells R) fixed keep (by decide) (by decide)
    (List.forall_mem_cons.mpr ⟨cells _ (List.mem_singleton_self _), h.cells.changes keep
      (spots_apart (by
        rw [main_slots]
        decide))⟩)
  obtain ⟨pcV, g, m1⟩ := t
  dsimp only at *
  rw [ite_eq_right on] at pcT
  subst pcT
  obtain ⟨c, path', pcC, link, regsC, a0, a1, a2, same⟩ := programCall
    (fixed.linked.work fixed.ses h1.work) room regsT
  have h2 := h1.put fixed 0#64 8 (fun m a => X86.StackReads.eight ..) (w := R.sp + 104#64)
    (by decide) (by decide) (by
      have slots : cellSlots ((104#64, 8, 0) :: mainCells R) =
        (104#64, 8) :: cellSlots (mainCells R) := rfl
      rw [slots, main_slots]
      decide)
  rw [BitVec.add_zero, ← same] at h2
  exact ⟨c, path.trans path', pcC, link, regsC, a0, a1, a2, h2⟩

/-- The slots that IsWitnessProgram may change. -/
private abbrev matchSlots : List (Word × Nat) :=
  [(18446744073709547424#64, 4192), (104#64, 24), (52#64, 4)]

/-- What it may change is in these slots. -/
private theorem match_ranges : matchShape.range (R.sp + 18446744073709551520#64) ::
    matchRest (R.sp + 104#64) (R.sp + 52#64) = spots R.sp matchSlots := by
  simp only [spots, matchSlots, matchRest, List.map_cons, List.map_nil, FrameShape.range,
    matchShape]
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- The version and the bytes of the program are known. -/
theorem foundProgram (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine (k + 1) u.mem (mainCells R) out cap rows out' cap' rows'
      temp)
    (site : VerifySite R.tested (verifyEntry + 646) u) (on : witnessFlag R.flags ≠ 0)
    (some : Script.witnessProgram? R.lockCode = some (version, program))
    (next : ∀ v new, VerifySite R.ruled (verifyEntry + 1062) v → v.regs 10 = 1 → new ≠ 0 →
      ShaReply.argument v.mem new (word program.length) = program →
      VerifyStage H S base start R mine k v.mem (foundCells R version new program.length) out cap
        rows out' cap' rows' ((new, program.length) :: temp) → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨c, path, pc, link, regs, a0, a1, a2, h1⟩ := seekProgram fixed h site on
  refine .code path ?_
  have ranges := match_ranges (R := R)
  have full : R.sp = R.sp + 18446744073709551520#64 + 96#64 := by
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have frame := fixed.frame.callee (inner := R.sp + 18446744073709551520#64) (taken := 96)
    (low := 4096) full (by decide) (by decide) (by decide)
  have inS : ∀ q ∈ matchRest (R.sp + 104#64) (R.sp + 52#64), Part q S := by
    intro q mem
    have : q ∈ spots R.sp matchSlots := ranges ▸ List.mem_cons_of_mem _ mem
    exact (R.slots (by decide) q this).trans fixed.frame.inside
  have apart : ∀ q ∈ matchRest (R.sp + 104#64) (R.sp + 52#64),
      Apart (matchShape.range (R.sp + 18446744073709551520#64)) q := by
    have first : matchShape.range (R.sp + 18446744073709551520#64) =
        (R.sp + 18446744073709547424#64, 4192) := (List.cons.inj ranges).1
    rw [first]
    simp only [matchRest, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨(show SlotsApart (18446744073709547424#64, 4192) (104#64, 24) by decide).spots,
      (show SlotsApart (18446744073709547424#64, 4192) (52#64, 4) by decide).spots⟩
  obtain ⟨old, trail, -⟩ := h1.trail
  have input := fixed.lock.later trail (qs := spots R.sp matchSlots) fun q mem =>
    ⟨R.range, List.mem_append_left _ (by simp [VerifyCall.ranges]), R.slots (by decide) q mem⟩
  have room := fixed.frame.room fixed.ses
  refine programMatch (sp := R.sp + 18446744073709551520#64) (vec := R.sp + 104#64)
    (dst := R.sp + 52#64) (script := R.lock) (data := R.lockData) (code := R.lockCode)
    (back := verifyEntry + 1062) (g := c.regs)
    ⟨fixed.ses, frame, by decide, inS, apart⟩ fixed.linked
    { pc := pc
      top := (regs (2, R.sp) (by simp [VerifyCall.ruled, VerifyCall.tested, VerifyCall.main,
        VerifyCall.early, VerifyCall.held, VerifyCall.live])).trans full
      saved := fun _ _ => rfl
      link := link
      even := by decide
      scriptArg := a0
      versionArg := a1
      vectorArg := a2
      empty := h1.cells (104#64, 8, 0) (by simp)
      aligned := room.even 104#64 8 (by decide)
      place := room.even 52#64 4 (by decide)
      input := by
        rw [ranges]
        exact input
      apart := (show SlotsApart (104#64, 24) (52#64, 4) by decide).spots
      work := h1.work } some fun v new done => ?_
  obtain ⟨names, trailV, listed⟩ := done.trail
  rw [ranges] at trailV
  have old : Cells v.mem R.sp ((0#64, 8, R.sp + 104#64) :: mainCells R) := by
    have slots : cellSlots ((0#64, 8, R.sp + 104#64) :: mainCells R) =
        (0#64, 8) :: cellSlots (mainCells R) := rfl
    refine Cells.keeps (m := c.mem) (fun z mem => h1.cells z ?_) trailV.keeps (fun q mem =>
      h1.work.owned ⟨S, List.mem_cons_self, (R.slots ?_ q mem).trans fixed.frame.inside⟩)
      (spots_apart ?_)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
    · rw [slots, main_slots]
      decide
    · rw [slots, main_slots]
      decide
  have last := done.last
  have stop := done.stop
  rw [BitVec.add_assoc] at last stop
  have back := done.site
  rw [← full] at back
  exact next v new ⟨back.pc, backRegs regs back ruledOwn⟩ done.value
    done.nonzero done.bytes
    (h1.called fixed trailV (spots_apart (by decide))
      (fun q mem => ⟨R.range, by simp [VerifyCall.ranges], R.slots (by decide) q mem⟩)
      (List.forall_mem_cons.mpr ⟨done.version, List.forall_mem_cons.mpr ⟨done.first,
        List.forall_mem_cons.mpr ⟨last, List.forall_mem_cons.mpr ⟨stop, old⟩⟩⟩⟩)
      (done.work.perm (temporary_first.symm.append_right mine))
      (List.forall_mem_cons.mpr ⟨.inl listed, fun b mem => .inr mem⟩))

end BtcLean.Impl.ISA.RV64.CoreScriptHash
