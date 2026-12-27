import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins.Regs
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes

/-!
# One input of `UpdateCoins`

Checked claims:

* `updateRound`: a round takes the coin of one input out of the view and writes it behind
  the other coins of the undo data.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell a b : Word} {tx : Tx} {coins : UtxoSet}
  {F : List (Word × Nat)} {height i : Nat} {m heap out : Memory}

set_option maxRecDepth 65536 in
/-- One input. -/
theorem updateRound (spend : SpendsCoins V lib m) (site : UpdateSite V r tx coins height F m)
    (start : readLE m (r 10) 8 = b) (plain : ¬tx.Coinbase) (lt : i < tx.body.inputs.val.length)
    {t : State} (now : UpdateLoop V lib cell b r tx coins F m i t) :
    Leads p lib t fun t => i + 1 < tx.body.inputs.val.length ∧
      UpdateLoop V lib cell b r tx coins F m (i + 1) t ∨
        UpdateDone V lib cell b r tx coins F m t := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, regs, u18, u21, saved, F', a, cs, size, head, undo, each, now⟩ := now
  dsimp only at at_ regs u18 u21 saved head undo now
  subst at_
  have stack := site.stack
  have header := site.undo
  have many := site.many
  unfold largeLimit at many
  have blockPart : Part (a + BitVec.ofNat 64 (48 * i), 48)
      (a, 48 * tx.body.inputs.val.length) := part_slice (by omega)
  obtain ⟨e, at_⟩ : ∃ e, a + BitVec.ofNat 64 (48 * i) = e := ⟨_, rfl⟩
  have object : Owned p.readable p.writable 8 (e, 48) := by
    have slice := owned_slice undo.own (o := 48 * i) (k := 48) (by omega)
    have aligned := undo.own.aligned
    have wrap := undo.wrap
    dsimp only at aligned
    rw [at_] at slice
    have fit : a.toNat + 48 * i < 2 ^ 64 := by omega
    refine ⟨⟨?_, slice.read⟩, slice.write⟩
    rw [← at_, BitVec.toNat_add, toNat_small (by omega), Nat.mod_eq_of_lt fit]
    omega
  have blockHeader : Apart (a, 48 * tx.body.inputs.val.length) (r 12, 24) :=
    now.away _ (.tail _ (.head _)) _ (List.mem_append_right _ (.head _))
  have blockStack : Apart (a, 48 * tx.body.inputs.val.length) (r 2 - 65728#64, 65728) :=
    now.away _ (.head _) _ (List.mem_append_right _ (.head _))
  rw [at_] at blockPart
  have elementHeader := blockHeader.mono blockPart
  have elementStack := blockStack.mono blockPart
  have gap := site.gap
  obtain ⟨u2, u8, u9, u20, u27, kept⟩ := id regs
  obtain ⟨first, last, limit⟩ := id head
  rw [at_] at last
  have code' := saved.code .updateCoins
  have host := saved.host
  have code := saved.code
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  replace now := fun _ : Unit => now
  replace spend : Unit → SpendsCoins V lib m := fun _ => spend
  rv_run code' 136 212
  rw [ite_eq_right (by rw [← at_]; exact offsets_ne (by omega) (by omega))]
  rv_run code'
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg, tall, -, -⟩ :=
    id saved
  have next : e + 48#64 = a + BitVec.ofNat 64 (48 * (i + 1)) := by
    rw [← at_, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  refine leads_pause (known := fun fin => Changes [(e, 48), (r 12 + 8#64, 8)] heap fin ∧
    UndoHead (r 12) a tx.body.inputs.val.length (i + 1) fin ∧ readLE fin (e + 36#64) 4 = 0#64 ∧
      UpdateSaved p lib cell r fin)
      ⟨by region, ⟨by rv_fact, ?_, by rv_fact⟩, ?_, ?_⟩ ?_
  · rw [← next]
    rv_fact
  · rv_fact
    decide
  · constructor <;> rv_fact
  clear saved s1 s8 s9 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 sg tall host code first last limit
    head
  rintro fin ⟨stores, head, empty, saved⟩
  have ownHeader : H.Owned heap (r 12) 24 := (now ()).mine (r 12, 24) (.tail _ (.head _))
  have ownStack : H.Owned heap (r 2 - 65728#64) 65728 := (now ()).mine _ (.head _)
  have ownBlock := undo.taken _ (.head _)
  have field : Part (r 12 + 8#64, 8) (r 12, 24) := by region
  have step := Since.changes (H := H) stores (by
    simpa using ⟨taken_part ownBlock blockPart, taken_part ownHeader field⟩)
  have still := changes_frozen (p := p) stores (by
    simpa using ⟨object.write, by region⟩)
  have blocksAway : ∀ g ∈ undoBlocks cs, Apart (a, 48 * tx.body.inputs.val.length) g :=
    fun g mem => (List.pairwise_cons.mp undo.gaps).1 g mem
  have headerAway (g : Word × Nat) (mem : g ∈ undoRanges a tx.body.inputs.val.length cs) :
      Apart g (r 12, 24) := (now ()).away _ (.tail _ (.head _)) g (List.mem_append_right _ mem)
  replace now := (now ()).beside (B := []) step still (by
    simpa using ⟨⟨_, _, .inl (.head _), blockPart⟩, ⟨_, _, .inr (.inr ⟨rfl, rfl⟩), field⟩⟩)
    undo.taken (by simp)
  rw [Nat.add_zero, List.append_nil] at now
  have behind := undo.behind (by omega)
  rw [size, at_] at behind
  have less : Part (a, 48 * cs.length) (a, 48 * tx.body.inputs.val.length) :=
    .head (by omega)
  replace undo := undo.through (F := []) step.plain (by simp)
    (by simpa using ⟨size ▸ behind, ((blockHeader.mono_right field).mono less).symm⟩)
    (fun g mem => by simpa using ⟨(blocksAway g mem).mono blockPart,
      ((headerAway g (.tail _ mem)).mono_right field).symm⟩)
  clear step still
  have header := now.mine (r 12, 24) (.tail _ (.head _))
  obtain ⟨⟨shown, fixed⟩, b', first, last, room, rows⟩ := (site.object.frozen now.same).inputs
  have begin_ := site.object.inputs.header.first now.same 8 (by decide)
  obtain rfl : b' = b := by rw [← first, begin_, start]
  obtain ⟨coin, found⟩ := site.found plain i lt
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64UpdateCoinsBase + 188#64 := by subst regs'; rfl
  have w10 : w 10 = r 11 := by subst regs'; rv_fact
  have w11 : w 11 = b' + BitVec.ofNat 64 (104 * i) := by subst regs'; rv_fact
  have w12 : w 12 = e := by subst regs'; rv_fact
  have w18 : w 18 = 18446744073709551615#64 := by subst regs'; rv_fact
  have w21 : w 21 = b' + BitVec.ofNat 64 (104 * i) := by subst regs'; rv_fact
  have wregs : UpdateRegs (b' + BitVec.ofNat 64 (104 * tx.body.inputs.val.length)) r w := by
    subst regs'
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  clear regs' regs u2 u8 u9 u18 u20 u21 u27 kept
  have w2 := wregs.u2
  have below : w 2 - 65568#64 = r 2 - 65728#64 := by rw [w2, BitVec.sub_sub]; rfl
  have low : Part (r 2 - 65728#64, 65568) (r 2 - 65728#64, 65728) := by region
  have row := rows.at lt
  have call : SpendSite V w (spendFirst coins tx i) F' tx.body.inputs.val[i].prevout coin fin := by
    refine { link := by rw [w1]; decide, stack := ?_, taken := ?_, off := ?_,
             view := by rw [w10]; exact now.view, point := by rw [w11]; exact row.point,
             still := .inl ?_, room := w10 ▸ now.room site.room ?_,
             found := (spendFirst_later site.once (Nat.le_refl _) lt).trans found,
             object := by rw [w12]; exact object, objectTaken := ?_, apart := ?_,
             empty := by rw [w12]; exact empty }
    · rw [below]
      region
    · rw [below]
      exact taken_part (now.mine _ (.head _)) low
    · rw [below]
      exact fun f mem => (now.away _ (.head _) f (List.mem_append_left _ mem)).mono_right low
    · rw [w11]
      exact row.record.fixed.part (.head (by decide))
    · unfold updateRoom spendRoom
      have := Nat.mul_le_mul_right V.cost lt
      rw [Nat.succ_mul] at this
      omega
    · rw [w12]
      exact taken_part (undo.taken _ (.head _)) blockPart
    · rw [below, w12]
      intro q mem
      rcases List.mem_append.mp mem with mem | mem
      · exact (now.gap _ (.head _) q mem).mono_right blockPart
      · obtain rfl := List.mem_singleton.mp mem
        exact elementStack.symm.mono low
  refine leads_spend (spend ()) now.same call keep ?_
  intro q out F'' d q2 kept' still q10 step grown view moved off
  rw [below, w10, w12] at step
  rw [w12] at moved
  rw [w10, ← spendFirst_next lt] at view
  have elementAway (g : Word × Nat) (mem : g ∈ undoBlocks cs) : Apart (e, 48) g :=
    (blocksAway g mem).mono blockPart
  have stackAway (g : Word × Nat) (mem : g ∈ undoRanges a tx.body.inputs.val.length cs) :
      Apart g (r 2 - 65728#64, 65728) := now.away _ (.head _) g (List.mem_append_right _ mem)
  have copy {x : Word} {k : Nat} (s : Word × Nat) (mem : s ∈ updateRanges r) (part : Part (x, k) s)
      (one : Apart (r 2 - 65728#64, 65568) (x, k)) (two : Apart (e, 48) (x, k)) :
      Copy fin out x x k := step.copy (taken_part (now.mine s mem) part) fun q inside => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with inside | rfl | rfl
    · exact (now.away s mem q (List.mem_append_left _ inside)).mono_right part
    · exact one
    · exact two
  have frame : Part (r 2 - 144#64, 144) (r 2 - 65728#64, 65728) := by region
  replace saved := saved.copied still (copy _ (.head _) frame (by region)
    (elementStack.mono_right frame))
  replace head := head.copied (copy _ (.tail _ (.head _)) .refl (gap.mono low) elementHeader)
  have mine := undo.taken
  have next := (undo.through step now.gap (by simpa using ⟨((stackAway _ (.head _)).mono
    less).symm.mono low, size ▸ behind⟩) (fun g mem => by simpa using
      ⟨(stackAway g (.tail _ mem)).symm.mono low, elementAway g mem⟩)).push (coin := coin) (d := d)
        (by omega) (by rw [size, at_]; exact moved) fun g mem q inside =>
          (grown.apart (a := g.1) (n := g.2) (mine g mem) (now.gap g mem) q
            (List.mem_append_right _ inside)).symm
  replace now := now.move step still grown view (by
    simpa using ⟨⟨_, _, .inr (.inl ⟨rfl, rfl⟩), low⟩, ⟨_, _, .inl (.head _), blockPart⟩⟩) mine off
  rw [← undoRanges_push, Nat.add_assoc, ← Nat.succ_mul] at now
  have held : UpdateHeld V r tx coins F m (i + 1) out := by
    refine ⟨F'', a, cs ++ [(coin, d)], by simp [size], head, next, fun j lt' small => ?_, now⟩
    rcases Nat.lt_or_ge j cs.length with less | more
    · rw [List.getElem_append_left less]
      exact each j lt' less
    · obtain rfl : j = i := by simp at small; omega
      subst size
      simpa using found
  rw [w1]
  obtain ⟨u2, u8, u9, u20, u27, kept⟩ := id wregs
  have regs : UpdateRegs (b' + BitVec.ofNat 64 (104 * tx.body.inputs.val.length)) r q := by
    constructor
    case kept => exact fun k mem => (kept' k (by revert k; decide)).trans (kept k mem)
    all_goals rv_fact
  have q18 : q 18 = 18446744073709551615#64 := (kept' 18 (by decide)).trans w18
  have q21 : q 21 = b' + BitVec.ofNat 64 (104 * i) := (kept' 21 (by decide)).trans w21
  clear step grown view moved off call kept' q2 copy wregs u2 u8 u9 u20 u27 kept w1 w2 w10 w11 w12
    w18 w21 keep slot slotFixed slotValue guard guardFixed
  obtain ⟨u2, u8, u9, u20, u27, kept⟩ := id regs
  have code' := saved.code .updateCoins
  rv_run code' 200 530
  rv_run code' 200 530
  rw [← BitVec.ofNat_add, show 104 * i + 104 = 104 * (i + 1) from rfl]
  rcases Nat.lt_or_ge (i + 1) tx.body.inputs.val.length with more | last
  · rw [ite_eq_right fun eq => offsets_ne (by omega) (by omega) eq.symm]
    refine .done (.inl ⟨more, rfl, ?_, by rv_fact, by rv_fact, saved, held⟩)
    constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact
  · obtain done : i + 1 = tx.body.inputs.val.length := by omega
    rw [ite_eq_left (by rw [done])]
    refine .done (.inr ⟨rfl, ?_, saved, done ▸ held⟩)
    constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
