import BtcLean.Impl.ISA.X86.NestedStage

/-!
  # The redeem script is a witness program on x86-64

  After a successful redeem script VerifyScript asks IsWitnessProgram about
  it. For a witness program the version and the bounds of the program are in
  the frame.

  Checked claims:
  * The version and the bytes are those of the reference function.
  * The redeem script and the two script stacks do not change.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs out stop out' dst : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k version cap cap' : Nat} {rows rows' : List StackRow}
  {code program : List UInt8} {u : State} {post : State → Prop}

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

/-- The function reaches the call of IsWitnessProgram. -/
private theorem askHeld (fixed : VerifyFixed p H lib S base start fs R)
    (h : HeldStage H S base start R mine k u.mem dst code.length out cap rows out' cap' rows'
      (heldBlocks dst code.length)) (held : HeldScript u.mem R dst code)
    (site : NestedSite fs R out stop out' (verifyEntry + 2760) u)
    (on : witnessFlag R.flags ≠ 0) :
    ∃ c heap, CheckedTrace p u c ∧ c.directionFlag = false ∧
      Calling R.sp fs c.regs heap programEntry (verifyEntry + 2953) c ∧
      c.regs 7 = R.sp + 240#64 ∧ c.regs 6 = R.sp + 108#64 ∧ c.regs 2 = R.sp + 176#64 ∧
      (∀ v, CallSite R.sp fs c.regs (verifyEntry + 2953) v →
        NestedSite fs R out stop out' (verifyEntry + 2953) v) ∧
      HeldScript c.mem R dst code ∧
      VerifyStage H S base start R mine k c.mem ((16#64, 8, R.sp + 176#64) ::
        heldCells R dst code.length out' rows'.length cap') out cap rows out' cap' rows'
        (heldBlocks dst code.length) := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  have at_ : pc = verifyEntry + 2760 := site.pc
  have at' : fsU = fs := site.tls
  dsimp only at h held
  subst at_ at'
  obtain ⟨-, t, path, pcT, tlsT, kept, same⟩ := nestedFlag (f := f)
    (fixed.linked.work fixed.ses h.work) room site.frame (h.cells (32#64, 4, witnessFlag R.flags)
      (by simp [heldCells, placeCells, swapCells, ruleCells])) on
  have site2 := site.step path pcT tlsT kept
  obtain ⟨pcU, g, f', m', fs'⟩ := t
  dsimp only at same pcT tlsT
  subst pcT tlsT same
  obtain ⟨-, c, path2, call, c7, c6, c2⟩ := nestedTest (f := f') (fs := fs')
    (fixed.linked.work fixed.ses h.work) room site2.top site2.frame
    (h.cells (24#64, 8, R.sp + 240#64) (by simp [heldCells, placeCells]))
  have h2 := h.put fixed 16#64 8 (fun m a => StackReads.eight ..) (w := R.sp + 176#64)
    (by decide) (by decide) fun z mem =>
      (show ∀ z ∈ heldSlots, SlotsApart (16#64, 8) z by decide) z (heldSlots_all z mem)
  have held2 := held.slots h fixed (os := [(16#64, 8)])
    (storeLE_changes (v := R.sp + 176#64)) (by decide) (by decide)
  refine ⟨c, _, path.trans path2, path2.direction.trans site2.direction,
    { call with kept := fun _ _ => rfl }, c7, c6, c2, fun v back => ?_,
    held2.slots (h2.forget fun v mem => List.mem_cons_of_mem _ mem) fixed (linkChanges call)
      (by decide) (by decide), h2.link fixed (pointerAbove heldAbove) call⟩
  exact site2.returned { back with kept := fun j mem => (back.kept j mem).trans (call.kept j mem) }

/-- The slots of the variables that survive. -/
private theorem heldKeep : ∀ z ∈ (16#64, 8) :: heldSlots,
    z ∉ [((8#64 : Word), 1), (32#64, 4), (176#64, 8)] →
      ∀ o ∈ matchSlots, SlotsApart o z := by decide

/-- The last variables are there before the call. -/
private theorem nestHeld {l n cap : Nat} {a : Word} :
    ∀ z ∈ (if l ≤ 28 then [] else [(240#64, 8, dst)]) ++ (40#64, 8, a + word (24 * cap)) ::
      R.cells, z ∈ heldCells R dst l a n cap := by
  intro z mem
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
  rcases List.mem_append.mp mem with mem | mem
  · exact List.mem_append_left _ mem
  · refine List.mem_append_right _ ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))))

/-- The call does not change their slots. -/
private theorem nestOther {l cap : Nat} {a : Word} :
    ∀ z ∈ (if l ≤ 28 then [] else [(240#64, 8, dst)]) ++ (40#64, 8, a + word (24 * cap)) ::
      R.cells,
      (z.1, z.2.1) ∉ [((8#64 : Word), 1), (32#64, 4), (176#64, 8)] := by
  intro z mem
  rcases List.mem_append.mp mem with mem | mem
  · split at mem
    · exact absurd mem List.not_mem_nil
    · obtain rfl := List.mem_singleton.mp mem
      dsimp only
      decide
  · have slots : ∀ s ∈ (40#64, 8) :: cellSlots R.cells,
        s ∉ [((8#64 : Word), 1), (32#64, 4), (176#64, 8)] := by
      rw [cells_slots]
      decide
    exact slots _ (show (z.1, z.2.1) ∈ cellSlots ((40#64, 8, a + word (24 * cap)) ::
      R.cells) from List.mem_map.mpr ⟨z, mem, rfl⟩)

/-- The redeem script is a witness program. The version and the bytes of the
program are known. -/
theorem nestedFound (fixed : VerifyFixed p H lib S base start fs R)
    (h : HeldStage H S base start R mine (k + 1) u.mem dst code.length out cap rows out' cap' rows'
      (heldBlocks dst code.length)) (held : HeldScript u.mem R dst code)
    (site : NestedSite fs R out stop out' (verifyEntry + 2760) u)
    (on : witnessFlag R.flags ≠ 0) (some : Script.witnessProgram? code = some (version, program))
    (next : ∀ v new, NestedSite fs R out stop out' (verifyEntry + 2953) v → v.regs 0 = 1 →
      new ≠ 0 → ShaReply.argument v.mem new (word program.length) = program →
      HeldScript v.mem R dst code →
      VerifyStage H S base start R mine k v.mem ((24#64, 8, R.sp + 240#64) ::
        (56#64, 8, out' + word (24 * rows'.length)) ::
        nestCells R dst code.length version new program.length out' cap') out cap rows out'
        cap' rows' ((new, program.length) :: heldBlocks dst code.length) →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨c, heap, path, dfC, call, c7, c6, c2, after, held1, h0⟩ := askHeld fixed h held site on
  have h1 := h0.forget fun v mem => List.mem_cons_of_mem _ mem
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
  have inR : ∀ q ∈ spots R.sp matchSlots, Part q S := fun q mem =>
    (R.slots (by decide) q mem).trans fixed.frame.inside
  have inS : ∀ q ∈ matchRest (R.sp + 176#64) (R.sp + 108#64), Part q S := fun q mem =>
    inR q (ranges ▸ List.mem_cons_of_mem _ mem)
  have apart : ∀ q ∈ matchRest (R.sp + 176#64) (R.sp + 108#64),
      Apart (matchShape.range (R.sp + 18446744073709551536#64)) q := by
    have first : matchShape.range (R.sp + 18446744073709551536#64) =
        (R.sp + 18446744073709547432#64, 4184) := (List.cons.inj ranges).1
    rw [first]
    simp only [matchRest, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨(show SlotsApart (18446744073709547432#64, 4184) (176#64, 24) by decide).spots,
      (show SlotsApart (18446744073709547432#64, 4184) (108#64, 4) by decide).spots⟩
  have clear (q : Word × Nat) (mem : q ∈ spots R.sp matchSlots) :
      Apart q (dst, code.length) := h1.heldAway held1.short (inR q mem)
    (spots_apart (zs := [(240#64, 28)]) (by decide) q mem _ (List.mem_singleton_self _))
  have input : ScriptInput p H c.mem (spots R.sp matchSlots) (R.sp + 240#64) dst code :=
    ⟨h1.heldAt fixed held1, h1.work.owned (r := (R.sp + 240#64, 32)) ⟨S, List.mem_cons_self,
      fixed.slot 240#64 32 (by decide)⟩, h1.work.owned (r := (dst, code.length))
      (heldInside fixed held1.short), fun q mem => spots_apart (zs := [(240#64, 32)]) (by decide)
        q mem _ (List.mem_singleton_self _), clear⟩
  refine programMatch (sp := R.sp + 18446744073709551536#64) (vec := R.sp + 176#64)
    (dst := R.sp + 108#64) (script := R.sp + 240#64) (data := dst) (code := code)
    (back := verifyEntry + 2953) (g := c.regs) (guard := R.guard)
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
      empty := h1.cells (176#64, 8, 0) (by simp [heldCells, placeCells, swapCells, ruleCells])
      input := by
        rw [ranges]
        exact input
      apart := (show SlotsApart (176#64, 24) (108#64, 4) by decide).spots
      work := h1.work } some fun v new done => ?_
  obtain ⟨names, trailV, listed⟩ := done.trail
  rw [ranges] at trailV
  have last := done.last
  have stop_ := done.stop
  rw [BitVec.add_assoc] at last stop_
  have old (z : Word × Nat × Word) (mem : z ∈ (16#64, 8, R.sp + 176#64) ::
      heldCells R dst code.length out' rows'.length cap')
      (other : (z.1, z.2.1) ∉ [((8#64 : Word), 1), (32#64, 4), (176#64, 8)]) :
      readLE v.mem (R.sp + z.1) z.2.1 = z.2.2 := by
    have slot : (z.1, z.2.1) ∈ (16#64, 8) :: heldSlots := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (heldSlots_all _ (List.mem_map.mpr ⟨z, mem, rfl⟩))
    refine Cells.keeps (vals := [z]) (List.forall_mem_singleton.mpr (h0.cells z mem)) trailV.keeps
      (fun q own => h1.work.owned ⟨S, List.mem_cons_self, (R.slots (os := (16#64, 8) :: heldSlots)
        (by decide) q ?_).trans fixed.frame.inside⟩) (spots_apart fun o own w at_ => ?_) z
      (List.mem_singleton_self _)
    · obtain rfl := List.mem_singleton.mp own
      exact List.mem_map.mpr ⟨_, slot, rfl⟩
    · obtain rfl := List.mem_singleton.mp at_
      exact heldKeep _ slot other o own
  have held2 := held1.after h1 fixed trailV.keeps clear
  refine next v new (after v ⟨done.site.pc, done.site.top.trans full.symm, done.site.kept,
    done.site.tls, done.site.direction⟩) done.value done.nonzero done.bytes held2
    (h1.called fixed trailV (spots_apart (by decide))
      (fun q mem => ⟨R.range, by simp [VerifyCall.ranges], R.slots (by decide) q mem⟩) ?_
      (done.work.perm (temporary_first.symm.append_right mine))
      (List.forall_mem_cons.mpr ⟨.inl listed, fun b mem => .inr mem⟩))
  refine List.forall_mem_cons.mpr ⟨old (24#64, 8, R.sp + 240#64)
      (by simp [heldCells, placeCells]) (by dsimp only; decide), List.forall_mem_cons.mpr
      ⟨old (56#64, 8, out' + word (24 * rows'.length))
        (by simp [heldCells, placeCells, swapCells]) (by dsimp only; decide),
    List.forall_mem_cons.mpr ⟨done.version, List.forall_mem_cons.mpr ⟨done.first,
    List.forall_mem_cons.mpr ⟨last, List.forall_mem_cons.mpr ⟨stop_, List.forall_mem_cons.mpr
      ⟨old (16#64, 8, R.sp + 176#64) (by simp) (by dsimp only; decide), List.forall_mem_cons.mpr
        ⟨old (268#64, 4, heldSize code.length) (by simp [heldCells]) (by dsimp only; decide),
          fun z mem => old z (List.mem_cons_of_mem _ (nestHeld z mem)) (nestOther z mem)⟩⟩⟩⟩⟩⟩⟩⟩

end BtcLean.Impl.ISA.X86.ScriptHash
