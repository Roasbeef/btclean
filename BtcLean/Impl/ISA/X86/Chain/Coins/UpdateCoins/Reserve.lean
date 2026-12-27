import BtcLean.Impl.ISA.X86.Chain.Coins.UpdateCoins.Start

/-!
# The storage for the undo data on x86-64

The compiled code contains `std::vector::reserve`. The vector is empty, so it asks for a
block with room for one coin for each input and has nothing to copy.

Checked claims:

* `updateReserve`: the function gets the block and goes to the first input.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HandingOver UndoAt UndoHead InputAt NullPoint Since
  add_sub_cancel_word changes_copy changes_frozen empty_copied ends_apart spendFirst taken_part
  undoBlocks undoRanges unused_grant)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r : Nat → Word} {f : Flags} {tx : Tx} {coins : UtxoSet} {F : List (Word × Nat)}
  {height : Nat} {m : Memory} {b : Word}

/-- The size of the storage. -/
private theorem times_forty_eight {n : Nat} :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 n <<< 1) <<< 4 = BitVec.ofNat 64 (48 * n) := by
  rw [BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = x
  bv_decide

set_option maxRecDepth 65536 in
/-- The storage for the undo data. -/
theorem updateReserve (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : UpdateSite V r tx coins height F m)
    (start : readLE m (r 7) 8 = b) {t : State} (now : UpdateReady V fs b r tx coins F m t) :
    Leads p lib t (UpdateLoop V fs b r tx coins F m 0) := by
  obtain ⟨pc, u, g, heap, base⟩ := t
  obtain ⟨at_, same, u4, u1, u3, u5, u12, u15, u14, u8, df, saved, header, now⟩ := now
  dsimp only at at_ same u4 u1 u3 u5 u12 u15 u14 u8 df saved header now
  subst at_ base
  have stack := site.stack
  have undo := site.undo
  have many := site.many
  have some := site.some
  unfold largeLimit at many
  obtain ⟨e1, e2, e3⟩ := empty_copied header site.empty
  have code' := saved.code .updateCoins
  replace now := fun _ : Unit => now
  clear header
  x_run code' 256
  rw [show (0#64).sshiftRight 4 * 12297829382473034411#64 = 0#64 by decide,
    @toNat_small tx.body.inputs.val.length (by omega)]
  refine leads_branch (fun _ => ?_) fun no => absurd some no
  x_run code' 256
  rw [times_forty_eight]
  refine leads_pause (known := fun mid => Changes [(r 4 - 128#64, 8), (r 4 - 120#64, 4)] heap mid ∧
    readLE mid (r 4 - 128#64) 8 = 4133670#64 ∧
    readLE mid (r 4 - 120#64) 4 = BitVec.setWidth 64 ((r 1).setWidth 32))
    ⟨by region, by x_fact, ?_⟩ ?_
  · x_fact
    rw [BitVec.ushiftRight_zero, ← u8]
    generalize u 8 = x
    bv_decide
  rintro mid ⟨stores, ret, tall⟩
  have whole : H.Owned heap (r 4 - 65704#64) 65712 := (now ()).mine _ (.head _)
  have pushed : Part (r 4 - 128#64, 8) (r 4 - 65704#64, 65712) := by region
  have spot : Part (r 4 - 120#64, 4) (r 4 - 65704#64, 65712) := by region
  have still := changes_frozen (p := user p) stores
    (by simpa using ⟨show RV64.Span (writes p) (r 4 - 128#64) 8 by region,
      show RV64.Span (writes p) (r 4 - 120#64) 4 by region⟩)
  have now' := (now ()).beside (B := []) (Since.changes stores
    (by simpa using ⟨taken_part whole pushed, taken_part whole spot⟩)) still
    (by simpa using ⟨.inl pushed, .inl spot⟩) (by simp) (by simp)
  rw [Nat.add_zero, List.append_nil] at now'
  have saved' := saved.copied host still (changes_copy stores
    (by simpa using ⟨show Apart (r 4 - 128#64, 8) (r 4 - 64#64, 72) by region,
      show Apart (r 4 - 120#64, 4) (r 4 - 64#64, 72) by region⟩))
  have ⟨_, _, keep, _, _⟩ := host
  have header := changes_copy (a := r 2) (n := 24) stores
    (by simpa using ⟨site.gap.mono pushed, site.gap.mono spot⟩)
  obtain ⟨e1, e2, e3⟩ := empty_copied header ⟨e1, e2, e3⟩
  clear stores now
  have code' := saved'.code .updateCoins
  have pos : 0 < 48 * tx.body.inputs.val.length := by omega
  have enough : ∃ k, H.room mid (k + units (48 * tx.body.inputs.val.length)) := by
    refine (now'.room site.room ?_).imp fun _ => V.room_heap
    unfold RV64.Chain.updateRoom RV64.Chain.spendRoom
    omega
  replace now' := fun _ : Unit => now'
  replace saved' := fun _ : Unit => saved'
  x_heap (leads_new (H := H) (n := 48 * tx.body.inputs.val.length) cover
    (small := site.many)) with q out same₁ keeps grant
  rw [show r 4 + 18446744073709547392#64 = r 4 - 4224#64 by bv_omega] at grant
  obtain ⟨a, q0⟩ : ∃ a, q 0 = a := ⟨_, rfl⟩
  rw [q0] at grant
  have kept : Keeps Wide.saved q (put (put (put (put (put (put u 13
      (BitVec.ofNat 64 (48 * tx.body.inputs.val.length))) 12 0#64) 7
      (BitVec.ofNat 64 (48 * tx.body.inputs.val.length))) 4 (r 4 + 18446744073709551488#64))
      2 0#64) 0 (BitVec.ofNat 64 (48 * tx.body.inputs.val.length))) := by assumption
  have top : q 4 = r 4 + 18446744073709551496#64 := by assumption
  have q4 : q 4 = r 4 - 120#64 := by rw [top]; bv_omega
  have df' : Forward q := by assumption
  have q3 : q 3 = r 7 := (kept 3 (by decide)).trans u3
  have q5 : q 5 = r 2 := (kept 5 (by decide)).trans u5
  have q12 : q 12 = 0#64 := kept 12 (by decide)
  have q13 : q 13 = BitVec.ofNat 64 (48 * tx.body.inputs.val.length) := kept 13 (by decide)
  have q14 : q 14 = r 6 := (kept 14 (by decide)).trans u14
  have own := (now' ()).mine _ (.head _)
  have ownHeader : H.Owned mid (r 2) 24 := (now' ()).mine (r 2, 24) (.tail _ (.head _))
  have low : Part (r 4 - 4224#64, 4096) (r 4 - 65704#64, 65712) := by region
  have guard : Part (r 4 - 64#64, 72) (r 4 - 65704#64, 65712) := by region
  have step := Since.grant grant
  have saved₂ := (saved' ()).copied host same₁ (step.copy (taken_part own guard)
    (by simpa using show Apart (r 4 - 4224#64, 4096) (r 4 - 64#64, 72) by region))
  have tall₂ : readLE out (r 4 - 120#64) 4 =
      BitVec.setWidth 64 (BitVec.setWidth 32 (r 1)) := by
    have frame := step.copy (a := r 4 - 120#64) (n := 4) (taken_part own spot)
      (by simpa using show Apart (r 4 - 4224#64, 4096) (r 4 - 120#64, 4) by region)
    x_fact
  have now₂ := (now' ()).beside (B := [(a, 48 * tx.body.inputs.val.length)]) step same₁
    (by simpa using .inl low) (by simp) (by simpa using unused_grant grant)
  rw [Nat.zero_add, List.nil_append] at now₂
  obtain ⟨e1, e2, e3⟩ := empty_copied (step.copy ownHeader (by simpa using site.gap.mono low))
    ⟨e1, e2, e3⟩
  obtain ⟨header, b', first, last, room, -⟩ := (site.object.frozen now₂.same).inputs
  obtain ⟨shown, fixed⟩ := header.user
  have begin_ := site.object.inputs.header.first now₂.same 8 (by decide)
  obtain rfl : b' = b := by rw [← first, begin_, start]
  have code' := saved₂.code .updateCoins
  clear now' saved' tall step keeps code' enough
  have code' := saved₂.code .updateCoins
  x_run code' 256
  x_run code' 256
  x_run code' 256
  refine leads_branch (fun yes => absurd yes.symm (Ne.symm
    (Ne.symm (ends_apart (by omega) (by omega))))) fun _ => ?_
  x_run code' 256
  have locals : Part (r 4 - 120#64, 48) (r 4 - 65704#64, 65712) := by region
  have gap : Apart (r 2, 24) (r 4 - 120#64, 48) := (site.gap.mono locals).symm
  refine leads_pause (known := fun fin => Changes [(r 2, 24), (r 4 - 120#64, 48)] out fin ∧
    UndoHead (r 2) a tx.body.inputs.val.length 0 fin ∧
    UpdateLocals (b' + BitVec.ofNat 64 (104 * tx.body.inputs.val.length)) r fin)
    ⟨by region, ⟨by x_fact, ?_, by x_fact⟩, ?_⟩ ?_
  · x_fact
    try rw [Nat.mul_zero]
    try exact (BitVec.add_zero _).symm
  · constructor
    case height =>
      x_fact
      rw [BitVec.ushiftRight_zero]
      generalize r 1 = x
      bv_decide
    all_goals x_fact
  rintro fin ⟨stores, head, kept'⟩
  have mine : H.Owned out a (48 * tx.body.inputs.val.length) := Heap.block_owned grant.live
  have own' : H.Owned out (r 2) 24 := (now₂.mine (r 2, 24) (.tail _ (.head _)))
  have own'' := now₂.mine _ (.head _)
  have step' := Since.changes (H := H) stores (by simpa using ⟨own', taken_part own'' locals⟩)
  have still := changes_frozen (p := user p) stores
    (by simpa using ⟨undo.write, show RV64.Span (writes p) (r 4 - 120#64) 48 by region⟩)
  have away : Apart (r 4 - 65704#64, 65712) (r 2, 24) := site.gap
  have saved₃ := saved₂.copied host still (changes_copy stores (by
    simpa using ⟨(away.mono (show Part (r 4 - 64#64, 72) (r 4 - 65704#64, 65712) by region)).symm,
      show Apart (r 4 - 120#64, 48) (r 4 - 64#64, 72) by region⟩))
  have now₃ := now₂.beside (B := []) step' still
    (by simpa using ⟨.inr (.inr .refl), .inr (.inl locals)⟩) (by simpa using mine) (by simp)
  rw [Nat.add_zero, List.append_nil] at now₃
  have nothing : UndoAt (user p) H a tx.body.inputs.val.length [] fin := by
    refine ⟨Nat.zero_le _, some, ?_, grant.nonzero, ?_, ?_, fun j lt => absurd lt
      (Nat.not_lt_zero j), by simp [undoRanges, undoBlocks]⟩
    · exact step'.blocks a _ pos grant.nonzero grant.live (by simp)
    · exact ⟨⟨by have := grant.aligned; dsimp only; omega, grant.fits.le,
        fun i lt => (H.usable _ _ (grant.fresh i lt)).1⟩, grant.fits.le,
        fun i lt => (H.usable _ _ (grant.fresh i lt)).2⟩
    · exact grant.fits
  refine .done ⟨rfl, rfl, ⟨by x_fact, by x_fact, by x_fact⟩, ?_, saved₃, kept', F, a, [], rfl,
    head, nothing, by simp, ?_⟩
  · rw [Nat.mul_zero, BitVec.add_zero]
    x_fact
  · simpa [undoRanges, undoBlocks, spendFirst, UtxoSet.spend] using now₃

end BtcLean.Impl.ISA.X86.Chain
