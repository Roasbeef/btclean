import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins
import BtcLean.Impl.ISA.RV64.Chain.Coins.Moving
import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins.Saved
import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins.Site

/-!
# The end of `UpdateCoins`

The last step of the function is the call of `AddCoins`, which returns to the caller of
`UpdateCoins`.

Checked claims:

* `UndoMade.through`: the undo data survives the call.
* `updateEnd`: the function gives back its frame and adds the coins of the outputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell a : Word} {tx : Tx} {coins coins' : UtxoSet}
  {R : Memory → Nat → Prop} {F F' G T : List (Word × Nat)} {spent height k : Nat}
  {m heap out : Memory}

/-- The undo data survives a step of a view that is apart from it. -/
theorem UndoMade.through (h : UndoMade p H a tx coins G heap) (step : Through H R F' T k heap out)
    (header : Copy heap out a a 24) (off : ∀ g ∈ G, ∀ q ∈ F' ++ T, Apart q g) :
    UndoMade p H a tx coins G out := by
  rcases h with ⟨coinbase, none, first, last, limit⟩ | ⟨plain, b, cs, rfl, head, undo, spent⟩
  · exact .inl ⟨coinbase, none, by rv_fact, by rv_fact, by rv_fact⟩
  · refine .inr ⟨plain, b, cs, rfl, head.copied header, undo.through step (fun g mem f inside =>
      off g mem f (List.mem_append_left _ inside)) (fun q mem =>
        (off _ (.head _) q (List.mem_append_right _ mem)).mono_right (.head ?_))
      (fun g mem q inside => off g (List.mem_cons_of_mem _ mem) q
        (List.mem_append_right _ inside)), spent⟩
    have := undo.fit
    omega

/-- The ranges of the undo data are in use. -/
theorem UndoMade.taken (h : UndoMade p H a tx coins G heap) : ∀ g ∈ G, H.Owned heap g.1 g.2 := by
  rcases h with ⟨-, rfl, -⟩ | ⟨-, b, cs, rfl, -, undo, -⟩
  · simp
  · exact undo.taken

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem updateEnd (cover : lib.Covers (heapLibrary H)) (add : AddsCoins V lib m)
    (site : UpdateSite V r tx coins height F m) (saved : UpdateSaved p lib cell r heap)
    (now : HandingOver V (updateRanges r) (r 11) coins' F m spent F' G heap)
    (few : spent ≤ spendRoom V tx.body.inputs.val.length)
    (undo : UndoMade p H (r 12) tx coins G heap)
    (rule : putFirst coins' tx height tx.body.outputs.val.length =
      coins.applyCore (tx.blockProvenance height) tx.body)
    (fresh : ¬tx.Coinbase → ∀ i < tx.body.outputs.val.length,
      coins'.lookup (madePoint tx i) = none)
    (u2 : u 2 = r 2 - 160#64) (u8 : u 8 = r 11) (u20 : u 20 = r 10) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64UpdateCoinsBase + 530#64, u, heap⟩
      (UpdateBack V r tx coins height F m) := by
  have stack := site.stack
  have link := site.link
  have code' := saved.code .updateCoins
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg, tall, host, code⟩ :=
    id saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  rv_run code'
  rv_run code'
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = r 1 := by subst regs'; rv_fact
  have w2 : w 2 = r 2 := by subst regs'; rv_fact
  have w10 : w 10 = r 11 := by subst regs'; rv_fact
  have w11 : w 11 = r 10 := by subst regs'; rv_fact
  have w12 : w 12 = r 13 := by subst regs'; rv_fact
  have w13 : w 13 = 0#64 := by subst regs'; rv_fact
  have wkept : Keeps CoreSha.saved w r := by subst regs'; rv_keeps
  clear regs' u2 u8 u20 kept
  have mine := now.mine _ (.head _)
  have low : Part (r 2 - 16688#64, 16688) (r 2 - 65728#64, 65728) := by region
  have away (f : Word × Nat) (mem : f ∈ F' ++ G) : Apart f (r 2 - 16688#64, 16688) :=
    (now.away _ (.head _) f mem).mono_right low
  have headerAway := now.away (r 12, 24) (.tail _ (.head _))
  have headerMine := now.mine (r 12, 24) (.tail _ (.head _))
  have call : PutSite V w tx coins' height F' heap := by
    refine ⟨by rw [w1]; exact link, by rw [w2]; region, by rw [w2]; exact taken_part mine low,
      by rw [w2]; exact fun f mem => away f (List.mem_append_left _ mem),
      by rw [w10]; exact now.view, by rw [w11]; exact site.object.frozen now.same,
      site.inverses.frozen now.same, w12.trans site.tall, site.high, w13, site.count, site.short,
      site.amounts, fresh,
      w10 ▸ now.room site.room (by unfold updateRoom; omega)⟩
  refine ((leads_addCoins host code cover (add.frozen now.same) call).frozen keep).mono ?_
  rintro t ⟨⟨⟨at_, top, kept⟩, -, step, F'', grown, view⟩, same⟩
  dsimp only at at_ top kept step grown same
  rw [w2, w10] at step
  rw [w10, rule] at view
  have next := (now.move (B := []) step same (by rwa [List.append_nil]) view (fun q mem =>
    ⟨_, List.mem_append_right _ (.head _), by
      obtain rfl := List.mem_singleton.mp mem
      exact low⟩) undo.taken (by simp)).less (k := updateRoom V tx) (by
      unfold updateRoom
      omega)
  rw [List.append_nil] at next
  have header : Copy heap t.mem (r 12) (r 12) 24 := step.copy headerMine fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact headerAway q (List.mem_append_left _ mem)
    · obtain rfl := List.mem_singleton.mp mem
      exact site.gap.mono low
  refine ⟨⟨at_.trans w1, top.trans w2, fun k mem => (kept k mem).trans (wkept k mem)⟩,
    next.step.keeps, next.step, F'', G, next.grown, next.view, undo.through step header
      (fun g mem q inside => ?_), next.gap⟩
  rcases List.mem_append.mp inside with inside | inside
  · exact now.gap g mem q inside
  · obtain rfl := List.mem_singleton.mp inside
    exact (away g (List.mem_append_right _ mem)).symm

end BtcLean.Impl.ISA.RV64.Chain
