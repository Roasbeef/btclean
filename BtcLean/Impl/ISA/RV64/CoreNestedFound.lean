import BtcLean.Impl.ISA.RV64.CoreNestedStage

/-!
  # The redeem script is a witness program on RV64

  After a successful redeem script VerifyScript asks IsWitnessProgram about
  it. For a witness program the version and the bounds of the program are in
  the frame.

  Checked claims:
  * The version and the bytes are those of the reference function.
  * The redeem script and the two script stacks do not change.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {out out' dst : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k version cap cap' : Nat} {rows rows' : List StackRow}
  {code program : List UInt8} {u : State} {post : State → Prop}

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

/-- The function reaches the call of IsWitnessProgram. -/
private theorem askHeld (fixed : VerifyFixed p H lib S base start R)
    (h : HeldStage H S base start R mine k u.mem dst code.length out cap rows out' cap' rows'
      (heldBlocks dst code.length)) (held : HeldScript u.mem R dst code)
    (site : VerifySite (R.ran out' rows'.length cap') (verifyEntry + 1544) u)
    (on : witnessFlag R.flags ≠ 0) :
    ∃ c, CheckedTrace p u c ∧ c.pc = programEntry ∧ c.regs 1 = verifyEntry + 1654 ∧
      Regs (R.ran out' rows'.length cap') c.regs ∧ c.regs 10 = R.sp + 152#64 ∧
      c.regs 11 = R.sp + 52#64 ∧ c.regs 12 = R.sp + 104#64 ∧ HeldScript c.mem R dst code ∧
      VerifyStage H S base start R mine k c.mem ((0#64, 8, R.sp + 104#64) ::
        runCells R dst code.length) out cap rows out' cap' rows'
        (heldBlocks dst code.length) := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1544 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, regs, same⟩ := acceptedFlag (fixed.linked.work fixed.ses h.work) hold
  rw [ite_eq_right on] at pc
  obtain ⟨pcU, g, m1⟩ := t
  dsimp only at *
  subst pc same
  obtain ⟨c, path2, pcC, link, regsC, a0, a1, a2, same⟩ := heldCall
    (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses) regs
    (h.cells _ List.mem_cons_self)
  have h2 := h.put fixed 0#64 8 (fun m a => X86.StackReads.eight ..) (w := R.sp + 104#64)
    (by decide) (by decide) (runFree (by decide) (by decide))
  have held2 := held.slots h fixed (os := [(0#64, 8)])
    (heap := storeLE 8 m1 R.sp (R.sp + 104#64)) (by simpa [spots] using storeLE_changes)
    (by decide) (by decide)
  rw [BitVec.add_zero, ← same] at h2
  rw [← same] at held2
  exact ⟨c, path.trans path2, pcC, link, regsC, a0, a1, a2, held2, h2⟩

/-- The slots of the variables that survive. -/
private theorem heldKeep : ∀ z ∈ (0#64, 8) :: (8#64, 8) :: heldSlots,
    z ∉ [((16#64 : Word), 8), (104#64, 8)] → ∀ o ∈ matchSlots, SlotsApart o z := by decide

/-- The last variables are there before the call. -/
private theorem nestHeld {l : Nat} :
    ∀ z ∈ (if l ≤ 28 then [] else [(152#64, 8, dst)]) ++ R.cells, z ∈ runCells R dst l := by
  intro z mem
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
  rcases List.mem_append.mp mem with mem | mem
  · exact List.mem_append_left _ mem
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))

/-- The call does not change their slots. -/
private theorem nestOther {l : Nat} :
    ∀ z ∈ (if l ≤ 28 then [] else [(152#64, 8, dst)]) ++ R.cells,
      (z.1, z.2.1) ∉ [((16#64 : Word), 8), (104#64, 8)] := by
  intro z mem
  rcases List.mem_append.mp mem with mem | mem
  · split at mem
    · exact absurd mem List.not_mem_nil
    · obtain rfl := List.mem_singleton.mp mem
      dsimp only
      decide
  · have slots : ∀ s ∈ cellSlots R.cells, s ∉ [((16#64 : Word), 8), (104#64, 8)] := by
      rw [cells_slots]
      decide
    exact slots _ (show (z.1, z.2.1) ∈ cellSlots R.cells from List.mem_map.mpr ⟨z, mem, rfl⟩)

/-- The redeem script is a witness program. The version and the bytes of the
program are known. -/
theorem nestedFound (fixed : VerifyFixed p H lib S base start R)
    (h : HeldStage H S base start R mine (k + 1) u.mem dst code.length out cap rows out' cap' rows'
      (heldBlocks dst code.length)) (held : HeldScript u.mem R dst code)
    (site : VerifySite (R.ran out' rows'.length cap') (verifyEntry + 1544) u)
    (on : witnessFlag R.flags ≠ 0) (some : Script.witnessProgram? code = some (version, program))
    (next : ∀ v new, VerifySite (R.ran out' rows'.length cap') (verifyEntry + 1654) v →
      v.regs 10 = 1 →
      new ≠ 0 → ShaReply.argument v.mem new (word program.length) = program →
      HeldScript v.mem R dst code →
      VerifyStage H S base start R mine k v.mem ((8#64, 8, R.sp + 152#64) ::
        nestCells R dst code.length version new program.length) out cap rows out' cap' rows'
        ((new, program.length) :: heldBlocks dst code.length) →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨c, path, pc, link, regs, a0, a1, a2, held1, h0⟩ := askHeld fixed h held site on
  have h1 := h0.forget fun v mem => List.mem_cons_of_mem _ mem
  refine .code path ?_
  have ranges := match_ranges (R := R)
  have full : R.sp = R.sp + 18446744073709551520#64 + 96#64 := by
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have frame := fixed.frame.callee (inner := R.sp + 18446744073709551520#64) (taken := 96)
    (low := 4096) full (by decide) (by decide) (by decide)
  have inR : ∀ q ∈ spots R.sp matchSlots, Part q S := fun q mem =>
    (R.slots (by decide) q mem).trans fixed.frame.inside
  have inS : ∀ q ∈ matchRest (R.sp + 104#64) (R.sp + 52#64), Part q S := fun q mem =>
    inR q (ranges ▸ List.mem_cons_of_mem _ mem)
  have apart : ∀ q ∈ matchRest (R.sp + 104#64) (R.sp + 52#64),
      Apart (matchShape.range (R.sp + 18446744073709551520#64)) q := by
    have first : matchShape.range (R.sp + 18446744073709551520#64) =
        (R.sp + 18446744073709547424#64, 4192) := (List.cons.inj ranges).1
    rw [first]
    simp only [matchRest, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨(show SlotsApart (18446744073709547424#64, 4192) (104#64, 24) by decide).spots,
      (show SlotsApart (18446744073709547424#64, 4192) (52#64, 4) by decide).spots⟩
  have clear (q : Word × Nat) (mem : q ∈ spots R.sp matchSlots) :
      Apart q (dst, code.length) := h1.heldAway held1.short (inR q mem)
    (spots_apart (zs := [(152#64, 28)]) (by decide) q mem _ (List.mem_singleton_self _))
  have input : ScriptInput p H c.mem (spots R.sp matchSlots) (R.sp + 152#64) dst code :=
    ⟨h1.heldAt (fun v mem => List.mem_cons_of_mem _ mem) fixed held1,
      h1.work.owned (r := (R.sp + 152#64, 32)) ⟨S, List.mem_cons_self,
      fixed.slot 152#64 32 (by decide)⟩, h1.work.owned (r := (dst, code.length))
      (heldInside fixed held1.short), fun q mem => spots_apart (zs := [(152#64, 32)]) (by decide)
        q mem _ (List.mem_singleton_self _), clear⟩
  have room := fixed.frame.room fixed.ses
  refine programMatch (sp := R.sp + 18446744073709551520#64) (vec := R.sp + 104#64)
    (dst := R.sp + 52#64) (script := R.sp + 152#64) (data := dst) (code := code)
    (back := verifyEntry + 1654) (g := c.regs)
    ⟨fixed.ses, frame, by decide, inS, apart⟩ fixed.linked
    { pc := pc
      top := (triedRegs regs).1.trans full
      saved := fun _ _ => rfl
      link := link
      even := by decide
      scriptArg := a0
      versionArg := a1
      vectorArg := a2
      empty := h1.cells (104#64, 8, 0) heldPlain
      aligned := room.even 104#64 8 (by decide)
      place := room.even 52#64 4 (by decide)
      input := by
        rw [ranges]
        exact input
      apart := (show SlotsApart (104#64, 24) (52#64, 4) by decide).spots
      work := h1.work } some fun v new done => ?_
  obtain ⟨names, trailV, listed⟩ := done.trail
  rw [ranges] at trailV
  have last := done.last
  have stop := done.stop
  rw [BitVec.add_assoc] at last stop
  have back := done.site
  rw [← full] at back
  have old (z : Word × Nat × Word) (mem : z ∈ (0#64, 8, R.sp + 104#64) ::
      runCells R dst code.length) (other : (z.1, z.2.1) ∉ [((16#64 : Word), 8), (104#64, 8)]) :
      readLE v.mem (R.sp + z.1) z.2.1 = z.2.2 := by
    have slot : (z.1, z.2.1) ∈ (0#64, 8) :: (8#64, 8) :: heldSlots := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (heldSlots_all _ (List.mem_map.mpr ⟨z, mem, rfl⟩)))
    refine Cells.keeps (vals := [z]) (List.forall_mem_singleton.mpr (h0.cells z mem)) trailV.keeps
      (fun q own => h1.work.owned ⟨S, List.mem_cons_self, (R.slots
        (os := (0#64, 8) :: (8#64, 8) :: heldSlots) (by decide) q ?_).trans fixed.frame.inside⟩)
      (spots_apart fun o own w at_ => ?_) z (List.mem_singleton_self _)
    · obtain rfl := List.mem_singleton.mp own
      exact List.mem_map.mpr ⟨_, slot, rfl⟩
    · obtain rfl := List.mem_singleton.mp at_
      exact heldKeep _ slot other o own
  have held2 := held1.after h1 fixed trailV.keeps clear
  refine next v new ⟨back.pc, backRegs regs back triedOwn⟩ done.value done.nonzero done.bytes held2
    (h1.called fixed trailV (spots_apart (by decide))
      (fun q mem => ⟨R.range, by simp [VerifyCall.ranges], R.slots (by decide) q mem⟩) ?_
      (done.work.perm (temporary_first.symm.append_right mine))
      (List.forall_mem_cons.mpr ⟨.inl listed, fun b mem => .inr mem⟩))
  refine List.forall_mem_cons.mpr ⟨old (8#64, 8, R.sp + 152#64) (by simp [runCells])
      (by dsimp only; decide),
    List.forall_mem_cons.mpr ⟨done.version, List.forall_mem_cons.mpr ⟨done.first,
    List.forall_mem_cons.mpr ⟨last, List.forall_mem_cons.mpr ⟨stop, List.forall_mem_cons.mpr
      ⟨old (0#64, 8, R.sp + 104#64) List.mem_cons_self (by dsimp only; decide),
        List.forall_mem_cons.mpr ⟨old (180#64, 4, heldSize code.length)
          (List.mem_cons_of_mem _ heldLength) (by dsimp only; decide),
          fun z mem => old z (List.mem_cons_of_mem _ (nestHeld z mem)) (nestOther z mem)⟩⟩⟩⟩⟩⟩⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
