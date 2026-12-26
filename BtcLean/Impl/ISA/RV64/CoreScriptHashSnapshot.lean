import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.RV64.CoreScriptHashCopy

/-!
  # The copy of the script stack on RV64

  After the unlocking script VerifyScript copies the stack. It needs the
  copy to run a redeem script.

  Checked claims:
  * The copy has the contents of the stack, and the stack is unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open CoreEval (Linked)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {out out' new pc : Word} {R : VerifyCall}
  {mine temp more rs os : List (Word × Nat)} {k cap cap' : Nat} {rows rows' : List StackRow}
  {vals news : List (Word × Nat × Word)} {u : State} {post : State → Prop}

/-- Steps in the frame and in the temporary blocks keep both stacks. -/
theorem VerifyStage.resume
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R)
    (keep : H.Keeps (rs ++ spots R.sp os) m heap) (own : ∀ r ∈ rs, ∃ b ∈ temp, Part r b)
    (gap : ∀ o ∈ os, ∀ z ∈ vectorSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216) {j : Nat}
    (state : VerifyState H S base start R mine j heap news
      (verifyBlocks out cap rows out' cap' rows' more)) :
    VerifyStage H S base start R mine j heap news out cap rows out' cap' rows' more := by
  have inner {r : Word × Nat} (mem : r ∈ spots R.sp os) : Part r S :=
    (R.slots fit r mem).trans fixed.frame.inside
  have listed {b : Word × Nat} (mem : b ∈ stackBlocks out cap rows ++ stackBlocks out' cap' rows') :
      b ∈ verifyBlocks out cap rows out' cap' rows' temp := by
    simp only [verifyBlocks, List.mem_append] at mem ⊢
    tauto
  refine h.after fixed keep (fun r mem z mem' => ?_) (fun r mem b mem' => ?_) state.cells
    state.work state.trail
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨b, mem, part⟩ := own r mem
      have part' : Part z S := (R.slots (os := vectorSlots) (by decide) z mem').trans
        fixed.frame.inside
      exact (h.away part' b (by simp [verifyBlocks, mem])).symm.mono part
    · exact spots_apart gap r mem z mem'
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨c, mem, part⟩ := own r mem
      have pairs := (List.pairwise_append.mp h.work.apart).1
      rw [verifyBlocks, ← List.append_assoc] at pairs
      exact ((List.pairwise_append.mp pairs).2.2 b mem' c mem).symm.mono part
    · exact h.away (inner mem) b (listed mem')

/-- The slots that the copy changes. -/
def copySlots : List (Word × Nat) := [(0#64, 16), (16#64, 8), (80#64, 24)]

/-- The variables of the copy. -/
def copyCells (n : Nat) : List (Word × Nat × Word) := [(0#64, 8, word (24 * n)), (8#64, 8, 1)]

/-- More variables above the scratch space. -/
theorem Above.append (h : Above vals) (g : Above news) : Above (vals ++ news) := by
  intro z mem
  rw [cellSlots, List.map_append, List.mem_append] at mem
  exact mem.elim (h z) (g z)

/-- A list of variables without the last ones. -/
theorem VerifyStage.forget
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (sub : ∀ v ∈ news, v ∈ vals) :
    VerifyStage H S base start R mine k m news out cap rows out' cap' rows' temp :=
  { h with cells := fun v mem => h.cells v (sub v mem) }

/-- A variable does not depend on its value. -/
theorem Above.names (h : Above vals) (same : cellSlots news = cellSlots vals) : Above news :=
  fun z mem => h z (same ▸ mem)

/-- An empty stack has no blocks. -/
theorem noBlocks : stackBlocks 0#64 0 [] = [] := rfl

/-- The stack is copied. -/
theorem copyStack (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine (k + rows.length + 1) u.mem vals out cap rows 0 0 [] [])
    (few : rows.length ≤ 1000) (above : Above vals)
    (gap : ∀ o ∈ copySlots, ∀ z ∈ cellSlots vals, SlotsApart o z)
    (on : R.flags &&& 1#64 = 1) (site : VerifySite R.main (verifyEntry + 224) u)
    (value : u.regs 10 = 1)
    (next : ∀ v new cap' copies, VerifySite R.main (verifyEntry + 254) v →
      copies.map StackRow.bytes = rows.map StackRow.bytes →
      VerifyStage H S base start R mine k v.mem (vals ++ [(8#64, 8, 1)]) out cap rows new cap'
        copies [] → Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room := fixed.frame.room fixed.ses
  have fits := h.stack.fits
  have small := h.stack.small
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 224 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, holdT, keep, cells, rest⟩ := firstPassed linked room hold value on
    h.stack.first (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.stack.last)
    (le_trans fits small)
  have kept := h.cells.changes keep (spots_apart fun o mem z mem' =>
    gap o (by simp only [copySlots, List.mem_cons] at mem ⊢; tauto) z mem')
  have h1 := h.changes (news := vals ++ copyCells rows.length) fixed keep
    (by decide) (by decide) fun v mem => (List.mem_append.mp mem).elim (kept v) (cells v)
  refine .code path ?_
  by_cases none : rows.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp none
    simp only [List.length_nil, ↓reduceIte] at rest
    obtain ⟨pcT, r15⟩ := rest
    obtain ⟨pcV, rV, mV⟩ := t
    dsimp only at *
    subst pcT
    obtain ⟨w, path', pcW, regs, same⟩ := copyEmpty (fixed.linked.work fixed.ses h1.work) room
      (headRegs holdT) r15
    rw [store_same (by simpa [BitVec.add_assoc, word] using h1.copy.last)] at same
    refine .code path' (next w 0 0 [] ⟨pcW, regs⟩ rfl ?_)
    rw [same]
    exact h1.fewer.forget (by simp [copyCells]; tauto)
  have pos : 0 < 24 * rows.length := by omega
  have all := above.append (news := copyCells rows.length)
    (by intro z mem; revert z; change ∀ z ∈ [((0#64 : Word), 8), (8#64, 8)], _; decide)
  simp only [none, ↓reduceIte] at rest
  obtain ⟨pcT, link, count⟩ := rest
  refine h1.state.create fixed all ⟨pcT, rfl, link, (mainRegs (headRegs holdT)).1,
    fun _ _ => rfl⟩ (by decide) count pos (by unfold heapLimit; omega)
    fun v siteV grant stateV => ?_
  have h3 := h1.resume (rs := []) (os := scratchSlots)
    (more := [(v.regs 10, 24 * rows.length)]) fixed grant.keeps (by simp) (by decide) (by decide)
    (stateV.perm (by
      simpa [verifyBlocks, noBlocks] using (List.perm_append_singleton _ _).symm))
  have holdV := backRegs holdT siteV (by
    simp [VerifyCall.main, VerifyCall.early, VerifyCall.held, VerifyCall.live, CoreSha.saved])
  have newEven : (v.regs 10).toNat % 8 = 0 := by have := grant.aligned; omega
  have some := grant.nonzero
  obtain ⟨pcV, rV, mV⟩ := v
  obtain rfl : pcV = verifyEntry + 748 := siteV.pc
  dsimp only at *
  obtain ⟨w, path', pcW, regs, same⟩ := copyOpen (fixed.linked.work fixed.ses h3.work) room
    holdV pos (by omega)
  refine .code path' ?_
  have keep4 : Changes (spots R.sp [(16#64, 8)]) mV w.mem :=
    same ▸ X86.StackReads.spot .refl _ (by decide)
  have apart16 : ∀ o ∈ [((16#64 : Word), 8)], ∀ z ∈ cellSlots (vals ++ copyCells rows.length),
      SlotsApart o z := by
    intro o mem z mem'
    obtain rfl := List.mem_singleton.mp mem
    rw [cellSlots, List.map_append, List.mem_append] at mem'
    refine mem'.elim (gap _ (by decide) z) fun mem' => ?_
    simp only [copyCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem'
    rcases mem' with rfl | rfl <;> decide
  have h4 := h3.changes (news := (vals ++ copyCells rows.length) ++ [(16#64, 8, rV 10)]) fixed
    keep4 (by decide) (by decide) fun v mem => (List.mem_append.mp mem).elim
      (h3.cells.changes keep4 (spots_apart apart16) v) fun mem => by
        obtain rfl := List.mem_singleton.mp mem
        rw [same]
        exact X86.StackReads.eight ..
  have all4 := all.append (news := [(16#64, 8, rV 10)])
    (by intro z mem; revert z; change ∀ z ∈ [((16#64 : Word), 8)], _; decide)
  have start4 : CopyState H S base start R mine (k + rows.length) w.mem
      ((vals ++ copyCells rows.length) ++ [(16#64, 8, rV 10)]) out cap rows (rV 10) [] [] := by
    refine ⟨?_, h4.stack, fun i lt => absurd lt (Nat.not_lt_zero _), Nat.zero_le _, rfl,
      h.even, newEven⟩
    simpa [copyBlocks, verifyBlocks, noBlocks, rowBlocks] using h4.state
  refine copyLoop fixed start4 (by simp) (by omega) all4
    ⟨pcW, by simpa [word] using regs⟩ h.short fun v copies siteE count h5 => ?_
  have linked5 := fixed.linked.work fixed.ses h5.state.work
  obtain ⟨pcE, rE, mE⟩ := v
  obtain rfl : pcE = verifyEntry + 956 := siteE.pc
  have holdE := siteE.regs
  dsimp only at *
  obtain ⟨w, path6, pc6, regs6, keep6, cells6⟩ := copyDone linked5 room holdE
    (h5.state.cells (16#64, 8, rV 10) (by simp))
    (h5.state.cells (0#64, 8, word (24 * rows.length)) (by simp [copyCells]))
  have own6 : H.Keeps ([] ++ spots R.sp [(80#64, 24)]) mE w.mem :=
    .changes keep6 fun r mem => h5.state.work.owned ⟨S, List.mem_cons_self,
      (R.slots (os := [(80#64, 24)]) (by decide) r mem).trans fixed.frame.inside⟩
  obtain ⟨stack6, copied6⟩ := h5.still fixed own6 (by decide) (by decide)
  have s6 := h5.state.changes (rs := []) (os := [(80#64, 24)]) fixed keep6 (by simp) (by decide)
    (h5.state.kept (rs := []) (os := [(80#64, 24)]) fixed own6 (by simp) (by
      intro o mem z mem'
      obtain rfl := List.mem_singleton.mp mem
      simp only [cellSlots, List.map_append, List.mem_append, copyCells, List.map_cons,
        List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at mem'
      rcases mem' with (mem' | rfl | rfl) | rfl
      · exact gap _ (by decide) z mem'
      all_goals decide) fun z mem => (all4 z mem).2)
  have same : copies.map StackRow.bytes = rows.map StackRow.bytes := by
    rw [h5.same, count, List.take_length]
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cells6
  obtain ⟨c1, c2, c3⟩ := cells6
  have order : (copyBlocks out cap rows (rV 10) copies []) =
      verifyBlocks out cap rows (rV 10) rows.length copies [] := by
    simp [copyBlocks, verifyBlocks, stackBlocks, blocks_some (show 24 * rows.length ≠ 0 by omega)]
  rw [order] at s6
  refine .code path6 (next w (rV 10) rows.length copies ⟨pc6, regs6⟩ same ?_)
  refine VerifyStage.forget ⟨s6.cells, stack6,
    ⟨c1, ?_, ?_, count.le, by omega, ⟨fun eq => absurd eq none, fun eq => absurd eq some⟩,
      copied6⟩, h.even, newEven, h.short, fun row mem => ?_, s6.work, s6.trail⟩ ?_
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd, count] using c2
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using c3
  · obtain ⟨row', mem', eq⟩ := List.mem_map.mp (same ▸ List.mem_map_of_mem mem)
    rw [← eq]
    exact h.short row' mem'
  · simp [copyCells]
    tauto

end BtcLean.Impl.ISA.RV64.CoreScriptHash
