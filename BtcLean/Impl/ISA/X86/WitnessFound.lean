import BtcLean.Impl.ISA.X86.ProgramMatch
import BtcLean.Impl.ISA.X86.WitnessLeave

/-!
  # VerifyScript finds a witness program on x86-64

  With the witness flag set, VerifyScript asks IsWitnessProgram for the
  version and the bytes of the program. The bytes are in a new block, and
  its bounds are in the frame.

  Checked claims:
  * The version and the bytes are those of the reference function.
  * The two script stacks do not change.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs out out' new : Word} {R : VerifyCall}
  {mine temp more rs os : List (Word × Nat)} {k j l cap cap' version : Nat}
  {rows rows' : List StackRow} {vals news : List (Word × Nat × Word)} {program : List UInt8}
  {names : List (Word × Nat)} {u : State} {post : State → Prop}

/-- A callee that works in the frame and at the status word may add
temporary blocks or remove them. -/
theorem VerifyStage.called
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R) (trail : HeapTrail H rs m heap names)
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
  (108#64, 4, word version) :: (176#64, 8, new) :: (184#64, 8, new + word l) ::
    (192#64, 8, new + word l) :: (16#64, 8, R.sp + 176#64) ::
    (32#64, 4, witnessFlag R.flags) :: mainCells R

/-- Their slots. -/
theorem found_slots : cellSlots (foundCells R version new l) = [((108#64 : Word), 4), (176#64, 8),
    (184#64, 8), (192#64, 8), (16#64, 8), (32#64, 4), (24#64, 4), (56#64, 8), (696#64, 8),
    (712#64, 8), (720#64, 8), (728#64, 8), (736#64, 8), (744#64, 8), (752#64, 8), (760#64, 8),
    (48#64, 8), (64#64, 8), (72#64, 8), (80#64, 8), (88#64, 4)] := rfl

/-- The variables before the call. -/
private abbrev askCells (R : VerifyCall) : List (Word × Nat × Word) :=
  (16#64, 8, R.sp + 176#64) :: (32#64, 4, witnessFlag R.flags) :: (176#64, 8, 0) :: mainCells R

/-- Their slots. -/
private theorem ask_slots : cellSlots (askCells R) = [((16#64 : Word), 8), (32#64, 4), (176#64, 8),
    (24#64, 4), (56#64, 8), (696#64, 8), (712#64, 8), (720#64, 8), (728#64, 8), (736#64, 8),
    (744#64, 8), (752#64, 8), (760#64, 8), (48#64, 8), (64#64, 8), (72#64, 8), (80#64, 8),
    (88#64, 4)] := rfl

/-- They lie above the scratch space. -/
private theorem askAbove : Above (askCells R) := by
  unfold Above
  rw [ask_slots]
  decide

/-- The function reaches the call of IsWitnessProgram. -/
private theorem askProgram (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (mainCells R) out cap rows out' cap' rows' temp)
    (site : VerifySite fs R (verifyEntry + 950) u) (on : witnessFlag R.flags ≠ 0) :
    ∃ t m, CheckedTrace p u t ∧ t.directionFlag = false ∧
      Calling R.sp fs t.regs m programEntry (verifyEntry + 1827) t ∧ t.regs 7 = R.lock ∧
      t.regs 6 = R.sp + 108#64 ∧ t.regs 2 = R.sp + 176#64 ∧ t.regs 5 = R.sp + 752#64 ∧
      t.regs 15 = R.err ∧ (∀ j ∈ [3, 12, 13], t.regs j = u.regs j) ∧
      VerifyStage H S base start R mine k t.mem (askCells R) out cap rows out' cap' rows' temp := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨k4, k5, k15⟩, regs, keep, cells⟩ := testWitness (f := f)
    (fs := fsU) (fixed.linked.work fixed.ses h.work) room frame
    (h.cells (88#64, 4, R.flags) (by simp [mainCells, VerifyCall.cells])) on
  have kept := h.cells.changes keep (spots_apart (by
    have slots : cellSlots (mainCells R) = (24#64, 4) :: (56#64, 8) :: cellSlots R.cells := rfl
    rw [slots, cells_slots]
    decide))
  have h1 := h.changes (news := (32#64, 4, witnessFlag R.flags) :: (176#64, 8, 0) :: mainCells R)
    fixed keep (by decide) (by decide)
    fun v mem => (List.mem_append.mp (show v ∈ [(32#64, 4, witnessFlag R.flags),
      (176#64, 8, 0)] ++ mainCells R from mem)).elim (cells v) (kept v)
  have dfT := path.direction.trans df
  obtain ⟨pcV, r', f', m', fsV⟩ := t
  dsimp only at *
  subst pcT tlsT
  obtain ⟨-, c, path', call, r7, r6, r2⟩ := matchCall (f := f') (fs := fsV)
    (fixed.linked.work fixed.ses h1.work) room (k4.trans top) (k5.trans frame)
    (h1.cells (56#64, 8, R.lock) (by simp [mainCells]))
  have h2 := h1.put fixed 16#64 8 (fun m a => StackReads.eight ..) (w := R.sp + 176#64)
    (by decide) (by decide) (by
      have slots : cellSlots ((32#64, 4, witnessFlag R.flags) :: (176#64, 8, 0) :: mainCells R) =
        (32#64, 4) :: (176#64, 8) :: (24#64, 4) :: (56#64, 8) :: cellSlots R.cells := rfl
      rw [slots, cells_slots]
      decide)
  have h3 := h2.link fixed askAbove call
  obtain ⟨c3, c5, c12, c13, c14, c15⟩ := calleeSaved_all.mp call.kept
  exact ⟨c, _, path.trans path', path'.direction.trans dfT, { call with kept := fun _ _ => rfl },
    r7, r6, r2, c5.trans (k5.trans frame), c15.trans (k15.trans r15),
    List.forall_mem_cons.mpr ⟨c3.trans (regs 3 (by simp)), List.forall_mem_cons.mpr
      ⟨c12.trans (regs 12 (by simp)), List.forall_mem_singleton.mpr
        (c13.trans (regs 13 (by simp)))⟩⟩, h3⟩

/-- The slots that IsWitnessProgram may change. -/
private abbrev matchSlots : List (Word × Nat) :=
  [(18446744073709547432#64, 4184), (176#64, 24), (108#64, 4)]

/-- What it may change is in these slots. -/
private theorem match_ranges : matchShape.range (R.sp + 18446744073709551536#64) ::
    matchRest (R.sp + 176#64) (R.sp + 108#64) = spots R.sp matchSlots := by
  simp only [spots, matchSlots, matchRest, List.map_cons, List.map_nil, FrameShape.range,
    matchShape]
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- The version and the bytes of the program are known. -/
theorem foundProgram (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine (k + 1) u.mem (mainCells R) out cap rows out' cap' rows'
      temp)
    (site : VerifySite fs R (verifyEntry + 950) u) (on : witnessFlag R.flags ≠ 0)
    (some : Script.witnessProgram? R.lockCode = some (version, program))
    (next : ∀ v new, VerifySite fs R (verifyEntry + 1827) v →
      (∀ j ∈ [3, 12, 13], v.regs j = u.regs j) → v.regs 0 = 1 → new ≠ 0 →
      ShaReply.argument v.mem new (word program.length) = program →
      VerifyStage H S base start R mine k v.mem (foundCells R version new program.length) out cap
        rows out' cap' rows' ((new, program.length) :: temp) → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨c, m1, path, dfC, call, c7, c6, c2, c5, c15, regs, h1⟩ := askProgram fixed h site on
  refine .code path ?_
  have ranges := match_ranges (R := R)
  have full : R.sp = R.sp + 18446744073709551536#64 + 80#64 := by
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have link : R.sp + 18446744073709551536#64 + 72#64 = R.sp - 8 := by
    rw [BitVec.add_assoc, linkSlot_eq]
    rfl
  have ret := call.link
  rw [call.top, ← link] at ret
  have frame := fixed.frame.callee (inner := R.sp + 18446744073709551536#64) (taken := 80)
    (low := 4104) full (by decide) (by decide) (by decide)
  have inS : ∀ q ∈ matchRest (R.sp + 176#64) (R.sp + 108#64), Part q S := by
    intro q mem
    have : q ∈ spots R.sp matchSlots := ranges ▸ List.mem_cons_of_mem _ mem
    exact (R.slots (by decide) q this).trans fixed.frame.inside
  have apart : ∀ q ∈ matchRest (R.sp + 176#64) (R.sp + 108#64),
      Apart (matchShape.range (R.sp + 18446744073709551536#64)) q := by
    have first : matchShape.range (R.sp + 18446744073709551536#64) =
        (R.sp + 18446744073709547432#64, 4184) := (List.cons.inj ranges).1
    rw [first]
    simp only [matchRest, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨(show SlotsApart (18446744073709547432#64, 4184) (176#64, 24) by decide).spots,
      (show SlotsApart (18446744073709547432#64, 4184) (108#64, 4) by decide).spots⟩
  obtain ⟨old, trail, -⟩ := h1.trail
  have input := fixed.lock.later trail (qs := spots R.sp matchSlots) fun q mem =>
    ⟨R.range, List.mem_append_left _ (by simp [VerifyCall.ranges]), R.slots (by decide) q mem⟩
  refine programMatch (sp := R.sp + 18446744073709551536#64) (vec := R.sp + 176#64)
    (dst := R.sp + 108#64) (script := R.lock) (data := R.lockData) (code := R.lockCode)
    (back := verifyEntry + 1827) (g := c.regs) (guard := R.guard)
    ⟨fixed.ses, frame, ⟨by decide, by decide⟩, inS, apart⟩ fixed.linked fixed.guard
    { pc := call.pc
      top := call.top.trans link.symm
      tls := call.tls
      direction := dfC
      saved := fun _ _ => rfl
      link := ret
      user := by decide
      scriptArg := c7
      versionArg := c6
      vectorArg := c2
      empty := h1.cells (176#64, 8, 0) (by simp)
      input := by
        rw [ranges]
        exact input
      apart := (show SlotsApart (176#64, 24) (108#64, 4) by decide).spots
      work := h1.work } some fun v new done => ?_
  obtain ⟨names, trailV, listed⟩ := done.trail
  rw [ranges] at trailV
  obtain ⟨v3, v5, v12, v13, -, v15⟩ := calleeSaved_all.mp done.site.kept
  have old : Cells v.mem R.sp ((16#64, 8, R.sp + 176#64) :: (32#64, 4, witnessFlag R.flags) ::
      mainCells R) := by
    have slots : cellSlots ((16#64, 8, R.sp + 176#64) :: (32#64, 4, witnessFlag R.flags) ::
      mainCells R) = (16#64, 8) :: (32#64, 4) :: (24#64, 4) :: (56#64, 8) ::
        cellSlots R.cells := rfl
    refine Cells.keeps (m := c.mem) (fun z mem => h1.cells z ?_) trailV.keeps (fun q mem =>
      h1.work.owned ⟨S, List.mem_cons_self, (R.slots ?_ q mem).trans fixed.frame.inside⟩)
      (spots_apart ?_)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_cons_self
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
    · rw [slots, cells_slots]
      decide
    · rw [slots, cells_slots]
      decide
  have last := done.last
  have stop := done.stop
  rw [BitVec.add_assoc] at last stop
  refine next v new ⟨done.site.pc, done.site.tls, done.site.direction,
    done.site.top.trans full.symm, v5.trans c5, v15.trans c15⟩
    (List.forall_mem_cons.mpr ⟨v3.trans (regs 3 (by simp)),
      List.forall_mem_cons.mpr ⟨v12.trans (regs 12 (by simp)), List.forall_mem_singleton.mpr
        (v13.trans (regs 13 (by simp)))⟩⟩) done.value done.nonzero done.bytes
    (h1.called fixed trailV (spots_apart (by decide))
      (fun q mem => ⟨R.range, by simp [VerifyCall.ranges], R.slots (by decide) q mem⟩)
      (List.forall_mem_cons.mpr ⟨done.version, List.forall_mem_cons.mpr ⟨done.first,
        List.forall_mem_cons.mpr ⟨last, List.forall_mem_cons.mpr ⟨stop, old⟩⟩⟩⟩)
      (done.work.perm (temporary_first.symm.append_right mine))
      (List.forall_mem_cons.mpr ⟨.inl listed, fun b mem => .inr mem⟩))

end BtcLean.Impl.ISA.X86.ScriptHash
