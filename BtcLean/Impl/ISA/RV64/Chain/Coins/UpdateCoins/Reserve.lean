import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins.Regs
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes

/-!
# The storage for the undo data

Checked claims:

* `updateReserve`: the function asks for a block with room for one coin for each input.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell a b : Word} {tx : Tx} {coins : UtxoSet}
  {F : List (Word × Nat)} {height : Nat} {m heap out : Memory}

/-- The size of the storage. -/
private theorem times_forty_eight {n : Nat} :
    (BitVec.ofNat 64 n <<< 1 + BitVec.ofNat 64 n) <<< 4 = BitVec.ofNat 64 (48 * n) := by
  rw [BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = x
  bv_decide

set_option maxRecDepth 65536 in
/-- The storage for the undo data. -/
theorem updateReserve (cover : lib.Covers (heapLibrary H))
    (site : UpdateSite V r tx coins height F m)
    (start : readLE m (r 10) 8 = b) {t : State} (now : UpdateReady V lib cell b r tx coins F m t) :
    Leads p lib t (UpdateLoop V lib cell b r tx coins F m 0) := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, regs, u17, u14, saved, header, now⟩ := now
  dsimp only at at_ regs u17 u14 saved header now
  subst at_
  have stack := site.stack
  have undo := site.undo
  have many := site.many
  have some := site.some
  have large := site.many
  unfold largeLimit at many
  obtain ⟨-, -, ⟨perItem, perItemFixed, inverse⟩⟩ := (site.inverses.frozen now.same).words
  obtain ⟨e1, e2, e3⟩ := empty_copied header site.empty
  obtain ⟨u2, u8, u9, u20, u27, kept⟩ := id regs
  have code' := saved.code .updateCoins
  replace now := fun _ : Unit => now
  clear header
  rv_run code' 118 620
  rw [show (0#64).sshiftRight 4 * 12297829382473034411#64 = 0#64 by decide,
    @toNat_small tx.body.inputs.val.length (by omega)]
  refine leads_branch (fun _ => ?_) fun no => absurd some no
  rv_run code'
  rw [times_forty_eight]
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
  have enough : ∃ k, H.room heap (k + units (48 * tx.body.inputs.val.length)) := by
    refine ((now ()).room site.room ?_).imp fun _ => V.room_heap
    unfold updateRoom spendRoom
    omega
  have pos : 0 < 48 * tx.body.inputs.val.length := by omega
  replace saved := fun _ : Unit => saved
  rv_heap (leads_new (n := 48 * tx.body.inputs.val.length) cover) with q out same₁ keeps _
  have grant : H.Grant [(r 2 - 160#64 - 4096#64, 4096)] heap out
    (48 * tx.body.inputs.val.length) (q 10) := by assumption
  rw [show r 2 - 160#64 - 4096#64 = r 2 - 4256#64 by rw [BitVec.sub_sub]; rfl] at grant
  obtain ⟨a, q10⟩ : ∃ a, q 10 = a := ⟨_, rfl⟩
  rw [q10] at grant
  have still : Frozen p heap out := by assumption
  have low : Part (r 2 - 4256#64, 4096) (r 2 - 65728#64, 65728) := by region
  have own := (now ()).mine _ (.head _)
  have ownHeader : H.Owned heap (r 12) 24 := (now ()).mine (r 12, 24) (.tail _ (.head _))
  have step := Since.grant grant
  have frame : Part (r 2 - 144#64, 144) (r 2 - 65728#64, 65728) := by region
  replace saved := (saved ()).copied still (step.copy (taken_part own frame)
    (by simpa using by region))
  replace now := (now ()).beside (B := [(a, 48 * tx.body.inputs.val.length)]) step still
    (by simpa using .inl low) (by simp) (by simpa using unused_grant grant)
  obtain ⟨e1, e2, e3⟩ := empty_copied (step.copy ownHeader (by simpa using site.gap.mono low))
    ⟨e1, e2, e3⟩
  obtain ⟨⟨shown, fixed⟩, b', first, last, room, -⟩ := (site.object.frozen now.same).inputs
  have begin_ := site.object.inputs.header.first now.same 8 (by decide)
  obtain rfl : b' = b := by rw [← first, begin_, start]
  have own'' := now.mine _ (.head _)
  replace now := fun _ : Unit => now
  have code' := saved.code .updateCoins
  have host := saved.host
  have code := saved.code
  rv_run code' 118
  rv_run code' 118
  rv_run code' 118
  rv_run code' 122 530
  rw [ite_eq_right (Ne.symm (ends_apart (by omega) (by omega)))]
  rv_run code' 200
  have away : Apart (r 2 - 144#64, 144) (r 12, 24) := site.gap.mono frame
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg, tall, -, -⟩ :=
    id saved
  refine leads_pause (known := fun fin => Changes [(r 12, 24), (r 2 - 136#64, 8)] out fin ∧
    UndoHead (r 12) a tx.body.inputs.val.length 0 fin ∧ UpdateSaved p lib cell r fin)
      ⟨by region, ⟨by rv_fact, by rv_fact, ?_⟩, ?_⟩ ?_
  · rv_fact
    rw [BitVec.add_comm]
  · constructor <;> rv_fact
  clear saved s1 s8 s9 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 sg tall host code
  rintro fin ⟨stores, head, saved⟩
  have mine : H.Owned out a (48 * tx.body.inputs.val.length) := Heap.block_owned grant.live
  have own' : H.Owned out (r 12) 24 := (now ()).mine (r 12, 24) (.tail _ (.head _))
  have word : Part (r 2 - 136#64, 8) (r 2 - 65728#64, 65728) := by region
  have step := Since.changes (H := H) stores (by simpa using ⟨own', taken_part own'' word⟩)
  have still := changes_frozen (p := p) stores (by simpa using ⟨undo.write, by region⟩)
  replace now := (now ()).beside (B := []) step still
    (by simpa using ⟨.inr (.inr .refl), .inr (.inl word)⟩) (by simpa using mine) (by simp)
  refine .done ⟨rfl, ?_, by rv_fact, by rv_fact, saved, F, a, [], rfl, head, ?_, by simp, ?_⟩
  · constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact
  · refine ⟨Nat.zero_le _, some, step.blocks a _ pos grant.nonzero grant.live (by simp),
      grant.nonzero, ⟨⟨by have := grant.aligned; dsimp only; omega, grant.fits.le,
        fun i lt => (H.usable _ _ (grant.fresh i lt)).1⟩, grant.fits.le,
        fun i lt => (H.usable _ _ (grant.fresh i lt)).2⟩, grant.fits, by simp, by
          simp [undoRanges, undoBlocks]⟩
  · simpa [undoRanges, undoBlocks, spendFirst, UtxoSet.spend] using now

end BtcLean.Impl.ISA.RV64.Chain
