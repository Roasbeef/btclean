import BtcLean.Impl.ISA.X86.Chain.Coins.SpendCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.UpdateCoins.Regs

/-!
# One input of `UpdateCoins` on x86-64

The compiled code contains `std::vector::emplace_back` and the constructor of an empty
coin. The vector has room, so it does not move.

Checked claims:

* `updateRound`: a round takes the coin of one input out of the view and writes it behind
  the other coins of the undo data.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HandingOver InputAt Since UndoAt UndoHead coinBlock offsets_ne
  spendFirst spendFirst_later spendFirst_next taken_part undoBlocks undoRanges undoRanges_push
  changes_copy changes_frozen owned_slice part_slice)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r : Nat → Word} {tx : Tx} {coins : UtxoSet} {F : List (Word × Nat)}
  {i height : Nat} {m : Memory} {b : Word}

set_option maxRecDepth 65536 in
/-- One input. -/
theorem updateRound (host : Host p lib fs) (spend : SpendsCoins V lib fs m)
    (site : UpdateSite V r tx coins height F m) (start : readLE m (r 7) 8 = b)
    (plain : ¬tx.Coinbase) (lt : i < tx.body.inputs.val.length) {t : State}
    (now : UpdateLoop V fs b r tx coins F m i t) :
    Leads p lib t fun t => i + 1 < tx.body.inputs.val.length ∧
      UpdateLoop V fs b r tx coins F m (i + 1) t ∨ UpdateDone V fs b r tx coins F m t := by
  obtain ⟨pc, u, g, heap, base⟩ := t
  obtain ⟨at_, same, regs, u3, saved, locals, F', a, cs, size, head, undo, each, now⟩ := now
  dsimp only at at_ same regs u3 saved locals head undo now
  subst at_ base
  have stack := site.stack
  have header := site.undo
  have many := site.many
  unfold largeLimit at many
  have blockPart : Part (a + BitVec.ofNat 64 (48 * i), 48)
      (a, 48 * tx.body.inputs.val.length) := part_slice (by omega)
  obtain ⟨e, at_⟩ : ∃ e, a + BitVec.ofNat 64 (48 * i) = e := ⟨_, rfl⟩
  have object : Owned (reads p) (writes p) 8 (e, 48) := by
    have slice := owned_slice undo.own (o := 48 * i) (k := 48) (by omega)
    have aligned := undo.own.aligned
    have wrap := undo.wrap
    dsimp only at aligned
    rw [at_] at slice
    have fit : a.toNat + 48 * i < 2 ^ 64 := by omega
    refine ⟨⟨?_, slice.read⟩, slice.write⟩
    rw [← at_, BitVec.toNat_add, toNat_small (by omega), Nat.mod_eq_of_lt fit]
    omega
  have blockHeader : Apart (a, 48 * tx.body.inputs.val.length) (r 2, 24) :=
    now.away _ (.tail _ (.head _)) _ (List.mem_append_right _ (.head _))
  have blockStack : Apart (a, 48 * tx.body.inputs.val.length) (r 4 - 65704#64, 65712) :=
    now.away _ (.head _) _ (List.mem_append_right _ (.head _))
  rw [at_] at blockPart
  have elementHeader := blockHeader.mono blockPart
  have elementStack := blockStack.mono blockPart
  have gap := site.gap
  obtain ⟨u4, u5, df⟩ := regs
  obtain ⟨first, last, limit⟩ := id head
  rw [at_] at last
  have code' := saved.code .updateCoins
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  replace now := fun _ : Unit => now
  replace spend : Unit → SpendsCoins V lib fs m := fun _ => spend
  have differ : ¬e = a + BitVec.ofNat 64 (48 * tx.body.inputs.val.length) := by
    rw [← at_]
    exact offsets_ne (by omega) (by omega)
  x_run code' 600
  refine leads_branch (fun yes => absurd yes differ) fun _ => ?_
  x_run code' 600
  rw [show readLE heap (r 4 + 18446744073709551496#64) 8 = r 6 from
    (show r 4 + 18446744073709551496#64 = r 4 - 120#64 by bv_omega) ▸ locals.view]
  have next : e + 48#64 = a + BitVec.ofNat 64 (48 * (i + 1)) := by
    rw [← at_, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have low : Part (r 4 - 65704#64, 65704) (r 4 - 65704#64, 65712) := by region
  have pushed : Part (r 4 - 128#64, 8) (r 4 - 65704#64, 65712) := by region
  have field : Part (r 2 + 8#64, 8) (r 2, 24) := by region
  have gapPushed : Apart (r 4 - 128#64, 8) (r 2, 24) := site.gap.mono pushed
  refine leads_pause (known := fun fin => Changes [(e, 48), (r 2 + 8#64, 8), (r 4 - 128#64, 8)]
    heap fin ∧ UndoHead (r 2) a tx.body.inputs.val.length (i + 1) fin ∧
      readLE fin (e + 36#64) 4 = 0#64 ∧ readLE fin (r 4 - 128#64) 8 = 4133097#64)
    ⟨by region, ⟨by x_fact, ?_, by x_fact⟩, ?_, by x_fact⟩ ?_
  · rw [← next]
    x_fact
  · x_fact
    try decide
  rintro fin ⟨stores, head, empty, ret⟩
  have ownHeader : H.Owned heap (r 2) 24 := (now ()).mine (r 2, 24) (.tail _ (.head _))
  have ownStack : H.Owned heap (r 4 - 65704#64) 65712 := (now ()).mine _ (.head _)
  have ownBlock := undo.taken _ (.head _)
  have step := Since.changes (H := H) stores (by
    simpa using ⟨taken_part ownBlock blockPart, taken_part ownHeader field,
      taken_part ownStack pushed⟩)
  have still := changes_frozen (p := user p) stores (by
    simpa using ⟨object.write, show RV64.Span (writes p) (r 2 + 8#64) 8 by region,
      show RV64.Span (writes p) (r 4 - 128#64) 8 by region⟩)
  have blocksAway : ∀ g ∈ undoBlocks cs, Apart (a, 48 * tx.body.inputs.val.length) g :=
    fun g mem => (List.pairwise_cons.mp undo.gaps).1 g mem
  have headerAway (g : Word × Nat) (mem : g ∈ undoRanges a tx.body.inputs.val.length cs) :
      Apart g (r 2, 24) := (now ()).away _ (.tail _ (.head _)) g (List.mem_append_right _ mem)
  have saved₂ := saved.copied host still (changes_copy stores (by
    simpa using ⟨(elementStack.mono_right
        (show Part (r 4 - 64#64, 72) (r 4 - 65704#64, 65712) by region)),
      (site.gap.mono (show Part (r 4 - 64#64, 72) (r 4 - 65704#64, 65712) by region)).symm.mono
        field,
      show Apart (r 4 - 128#64, 8) (r 4 - 64#64, 72) by region⟩))
  have locals₂ := locals.copied (step.copy (a := r 4 - 120#64) (n := 48)
    (taken_part ownStack (by region)) (by
      simpa using ⟨(elementStack.mono_right
          (show Part (r 4 - 120#64, 48) (r 4 - 65704#64, 65712) by region)),
        (site.gap.mono (show Part (r 4 - 120#64, 48) (r 4 - 65704#64, 65712) by region)).symm.mono
          field,
        show Apart (r 4 - 128#64, 8) (r 4 - 120#64, 48) by region⟩))
  have now₂ := (now ()).beside (B := []) step still (by
    simpa using ⟨⟨_, _, .inl (.head _), blockPart⟩, ⟨_, _, .inr (.inr ⟨rfl, rfl⟩), field⟩,
      ⟨_, _, .inr (.inl ⟨rfl, rfl⟩), pushed⟩⟩) undo.taken (by simp)
  rw [Nat.add_zero, List.append_nil] at now₂
  have behind := undo.behind (by omega)
  rw [size, at_] at behind
  have less : Part (a, 48 * cs.length) (a, 48 * tx.body.inputs.val.length) := .head (by omega)
  have pushedBlock : Apart (r 4 - 128#64, 8) (a, 48 * tx.body.inputs.val.length) :=
    (blockStack.mono_right pushed).symm
  replace undo := undo.through (F := []) step.plain (by simp)
    (by simpa using ⟨size ▸ behind, ((blockHeader.mono_right field).mono less).symm,
      pushedBlock.mono_right less⟩)
    (fun g mem => by simpa using ⟨(blocksAway g mem).mono blockPart,
      ((headerAway g (.tail _ mem)).mono_right field).symm,
      (((now ()).away _ (.head _) g (List.mem_append_right _ (.tail _ mem))).mono_right
        pushed).symm⟩)
  clear step still
  have header := now₂.mine (r 2, 24) (.tail _ (.head _))
  have rows := (site.object.frozen now₂.same).inputs
  obtain ⟨_, b', first', last', room, rows⟩ := rows
  have begin_ := site.object.inputs.header.first now₂.same 8 (by decide)
  obtain rfl : b' = b := by rw [← first', begin_, start]
  obtain ⟨coin, found⟩ := site.found plain i lt
  have row := rows.at lt
  suffices enter : ∀ (w : Nat → Word) (g' : Flags), w 4 = r 4 - 128#64 → w 7 = r 6 →
      w 6 = b' + BitVec.ofNat 64 (104 * i) → w 2 = e → w 3 = b' + BitVec.ofNat 64 (104 * i) →
      w 5 = r 2 → Forward w → Leads p lib ⟨coreAMD64SpendCoinBase, w, g', fin, fs⟩ fun t =>
        i + 1 < tx.body.inputs.val.length ∧ UpdateLoop V fs b' r tx coins F m (i + 1) t ∨
          UpdateDone V fs b' r tx coins F m t by
    refine enter _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals x_fact
  intro w g' w4 w7 w6 w2 w3 w5 wdf
  have below : w 4 - 65576#64 = r 4 - 65704#64 := by rw [w4]; bv_omega
  have short : Part (r 4 - 65704#64, 65584) (r 4 - 65704#64, 65712) := by region
  have call : SpendSite V w (spendFirst coins tx i) F' tx.body.inputs.val[i].prevout coin fin := by
    refine { link := by rw [w4, ret]; simp only [canonical_literal, Nat.reducePow, Nat.reduceLT],
             df := wdf, stack := ?_, top := ?_, taken := ?_, off := ?_,
             view := by rw [w7]; exact now₂.view, point := by rw [w6]; exact row.point,
             still := .inl ?_, room := w7 ▸ now₂.room site.room ?_,
             found := (spendFirst_later site.once (Nat.le_refl _) lt).trans found,
             object := by rw [w2]; exact object, objectTaken := ?_, apart := ?_,
             empty := by rw [w2]; exact empty }
    · rw [below]
      region
    · rw [w4]
      region
    · rw [below]
      exact taken_part (now₂.mine _ (.head _)) short
    · rw [below]
      exact fun f mem => (now₂.away _ (.head _) f (List.mem_append_left _ mem)).mono_right short
    · rw [w6]
      exact row.record.fixed.part (.head (by decide))
    · unfold RV64.Chain.updateRoom RV64.Chain.spendRoom
      have := Nat.mul_le_mul_right V.cost lt
      rw [Nat.succ_mul] at this
      omega
    · rw [w2]
      exact taken_part (undo.taken _ (.head _)) blockPart
    · rw [below, w2]
      intro q mem
      rcases List.mem_append.mp mem with mem | mem
      · exact (now₂.gap _ (.head _) q mem).mono_right blockPart
      · obtain rfl := List.mem_singleton.mp mem
        exact (elementStack.mono_right short).symm
  refine leads_spend (spend ()) now₂.same call keep ?_
  intro q g₂ out F'' d q4 qkept qdf still q0 step grown view moved off
  rw [below, w7, w2] at step
  rw [w2] at moved
  rw [w7, ← spendFirst_next lt] at view
  rw [w4, ret]
  have q3 : q 3 = b' + BitVec.ofNat 64 (104 * i) := (qkept 3 (by decide)).trans w3
  have q5 : q 5 = r 2 := (qkept 5 (by decide)).trans w5
  have top : q 4 = r 4 - 120#64 := by rw [q4, w4]; bv_omega
  have mine := undo.taken
  have lower : Part (r 4 - 65704#64, 65576) (r 4 - 65704#64, 65712) := by region
  have stackAway (g : Word × Nat) (mem : g ∈ undoRanges a tx.body.inputs.val.length cs) :
      Apart g (r 4 - 65704#64, 65712) := now₂.away _ (.head _) g (List.mem_append_right _ mem)
  have elementAway (g : Word × Nat) (mem : g ∈ undoBlocks cs) : Apart (e, 48) g :=
    (blocksAway g mem).mono blockPart
  have copy {x : Word} {k : Nat} (s : Word × Nat) (mem : s ∈ updateRanges r) (part : Part (x, k) s)
      (one : Apart (r 4 - 65704#64, 65576) (x, k)) (two : Apart (e, 48) (x, k)) :
      Copy fin out x x k := step.copy (taken_part (now₂.mine s mem) part) fun q' inside => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with inside | rfl | rfl
    · exact (now₂.away s mem q' (List.mem_append_left _ inside)).mono_right part
    · exact one
    · exact two
  have guardPart : Part (r 4 - 64#64, 72) (r 4 - 65704#64, 65712) := by region
  have localsPart : Part (r 4 - 120#64, 48) (r 4 - 65704#64, 65712) := by region
  have saved₃ := saved₂.copied host still (copy _ (.head _) guardPart
    (show Apart (r 4 - 65704#64, 65576) (r 4 - 64#64, 72) by region)
    (elementStack.mono_right guardPart))
  have locals₃ := locals₂.copied (copy _ (.head _) localsPart
    (show Apart (r 4 - 65704#64, 65576) (r 4 - 120#64, 48) by region)
    (elementStack.mono_right localsPart))
  have head₂ := head.copied (copy _ (.tail _ (.head _)) .refl (site.gap.mono lower)
    elementHeader)
  have next' := (undo.through step now₂.gap
    (by simpa using ⟨((stackAway _ (.head _)).mono less).symm.mono lower, size ▸ behind⟩)
    (fun g mem => by simpa using
      ⟨(stackAway g (.tail _ mem)).symm.mono lower, elementAway g mem⟩)).push (coin := coin)
    (d := d) (by omega) (by rw [size, at_]; exact moved) fun g mem q' inside =>
      (grown.apart (a := g.1) (n := g.2) (mine g mem) (now₂.gap g mem) q'
        (List.mem_append_right _ inside)).symm
  have now₃ := now₂.move step still grown view (by
    simpa using ⟨⟨_, _, .inr (.inl ⟨rfl, rfl⟩), lower⟩, ⟨_, _, .inl (.head _), blockPart⟩⟩)
    mine off
  rw [← undoRanges_push, Nat.add_assoc, ← Nat.succ_mul] at now₃
  have held : UpdateHeld V r tx coins F m (i + 1) out := by
    refine ⟨F'', a, cs ++ [(coin, d)], by simp [size], head₂, next', fun j lt' small => ?_, now₃⟩
    rcases Nat.lt_or_ge j cs.length with less | more
    · rw [List.getElem_append_left less]
      exact each j lt' less
    · obtain rfl : j = i := by simp at small; omega
      subst size
      simpa using found
  clear step grown view moved off call copy locals₂ saved₂ now₂ next' now₃
  have end_ := locals₃.last
  have code' := saved₃.code .updateCoins
  x_run code' 256 600
  x_run code' 256 600
  rw [← BitVec.ofNat_add, show 104 * i + 104 = 104 * (i + 1) from rfl]
  rcases Nat.lt_or_ge (i + 1) tx.body.inputs.val.length with more | final
  · refine leads_branch (fun yes => absurd yes.symm (offsets_ne (by omega) (by omega)))
      fun _ => ?_
    exact .done (.inl ⟨more, rfl, rfl, ⟨by x_fact, by x_fact, by x_fact⟩, by x_fact, saved₃,
      locals₃, held⟩)
  · obtain done : i + 1 = tx.body.inputs.val.length := by omega
    refine leads_branch (fun _ => ?_) fun no => absurd (by rw [done]) no
    exact .done (.inr ⟨rfl, rfl, ⟨by x_fact, by x_fact, by x_fact⟩, saved₃, locals₃,
      done ▸ held⟩)

end BtcLean.Impl.ISA.X86.Chain
