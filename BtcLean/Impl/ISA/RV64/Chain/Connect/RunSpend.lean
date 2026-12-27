import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins
import BtcLean.Impl.ISA.RV64.Chain.Connect.LiteralLast
import BtcLean.Impl.ISA.RV64.Chain.Connect.Parts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunSite
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunUndone
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.HashNext

/-!
# The coins of the other transactions in the loop of `ConnectBlock`

Checked claims:

* `runSpend`: the function applies a transaction that is not a coinbase to the view. It keeps the
  spent coins in the undo data, in the order of the inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u w : Nat → Word} {cell a b : Word} {C : ConnectContext} {K : ScriptCaches p H}
  {F F' : List (Word × Nat)} {coins : UtxoSet} {o : RunOwn} {used len i fees cost total : Nat}
  {txs : List Tx} {tx : Tx} {spends : List Coin} {e : Word × BlockHeader} {rest : Branch}
  {m heap : Memory}

/-- Two offsets of entries in the undo data are different. -/
private theorem entry_ne (x : Word) {j n : Nat} (lt : j < n) (fits : 24 * n < 2 ^ 64) :
    x + BitVec.ofNat 64 (24 * j) ≠ x + BitVec.ofNat 64 (24 * n) := fun eq => by
  have := congrArg BitVec.toNat ((BitVec.add_right_inj x).mp eq)
  rw [toNat_small (by omega), toNat_small (by omega)] at this
  omega

set_option maxRecDepth 65536 in
/-- The call of `UpdateCoins` for a later transaction. -/
theorem runSpend (cover : lib.Covers (heapLibrary H)) (add : AddsCoins V lib m)
    (spend : SpendsCoins V lib m) (site : RunSite p lib r C txs e rest b m) (fit : TxFit tx)
    (object : TxAt p a tx heap) (plain : ¬tx.Coinbase) (found : tx.inputCoins? coins = some spends)
    (fresh : ∀ j < tx.body.outputs.val.length, coins.lookup (madePoint tx j) = Option.none)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : used + updateRoom V tx ≤ total)
    (at_ : o.rows.length + 1 = i) (lt : i < o.count) (small : o.count < 2 ^ 31)
    (same : Keeps lateKept w u)
    (now : RunState V lib cell r C K F m a i cost fees coins used F' o len u heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 2476#64, w, heap⟩ fun t =>
      t.pc = coreRV64ConnectBlockBase + 2554#64 ∧ Keeps lateKept t.regs u ∧
        readLE t.mem (r 2 - 2128#64) 8 = 0#64 ∧ readLE t.mem (r 2 - 2120#64) 8 = 0#64 ∧
          ∃ F'' row, row.2.map Prod.fst = spends ∧ RunState V lib cell r C K F m a i cost fees
            (coins.applyCore (tx.blockProvenance C.height) tx.body) (used + updateRoom V tx) F''
              { o with rows := o.rows ++ [row] } len u t.mem := by
  have stack := site.stack
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  have index := now.numbers.index
  have above := (site.branch.frozen now.memory.over.same).1
  have height := above.height
  rw [← site.tip, ← site.tall] at height
  obtain ⟨shown, fixed⟩ : Given p 8 (r 13, 28) := by rw [site.tip]; exact above.links
  have low := site.low
  have tall := site.tall
  have last := now.memory.undoLast
  have edge := now.memory.undoEdge
  have next : o.rows.length < o.count - 1 := by omega
  have entry : Owned p.readable p.writable 8 (o.undo + BitVec.ofNat 64 (24 * o.rows.length), 24) :=
    RunOwn.entry_own now.memory.undoOwn next
  have nonzero : BitVec.ofNat 64 i ≠ 0#64 := fun eq => by
    have := congrArg BitVec.toNat eq
    rw [toNat_small (by omega)] at this
    exact absurd this (by simp; omega)
  have undoMem : o.undoBlock ∈ o.ranges := .tail _ (.head _)
  have inside := RunOwn.entry_part next
  have entryOff : Apart (o.undo + BitVec.ofNat 64 (24 * o.rows.length), 24)
      (r 2 - 1051696#64, 1051696) :=
    (now.memory.over.away _ (.head _) _ (List.mem_append_right _ undoMem)).mono inside
  obtain ⟨x, place⟩ : ∃ x, o.undo + BitVec.ofNat 64 (24 * o.rows.length) = x := ⟨_, rfl⟩
  have entryIs : o.entry = (x, 24) := congrArg (·, 24) place
  have most := now.memory.undoOwn.read.1
  dsimp only at most
  have full := entry_ne o.undo next (by omega)
  have after : o.undo + BitVec.ofNat 64 (24 * (o.rows.length + 1)) = x + 24#64 := by
    rw [Nat.mul_succ, BitVec.ofNat_add, ← BitVec.add_assoc, place]
  rw [place] at last entry entryOff full
  have code' := connectSpends_loaded (now.saved.code .connectBlock)
  rv_run code' 208
  rw [ite_eq_right nonzero]
  rv_run code'
  rw [ite_eq_right full]
  rv_run code'
  rw [sext_word (n := C.height) (by omega)]
  refine name_regs fun v regs' => ?_
  have v1 : v 1 = coreRV64ConnectBlockBase + 2554#64 := by subst regs'; rfl
  have v2 : v 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have v10 : v 10 = a := by subst regs'; rv_fact
  have v11 : v 11 = r 14 := by subst regs'; rv_fact
  have v12 : v 12 = x := by subst regs'; rv_fact
  have v13 : v 13 = BitVec.ofNat 64 C.height := by subst regs'; rv_fact
  replace same : Keeps lateKept v u := by
    subst regs'
    clear u2 u8 u9 u21 u24 u26 kept v2 v10 v11 v12 v13
    rv_keeps
  clear regs' u2 u8 u9 u21 u24 u26 kept
  refine leads_pause (known := fun mid => Changes [(r 2 - 2128#64, 24), (x, 24),
    (r 2 - 2216#64, 8)] heap mid ∧ TxAt p a tx mid ∧
      (readLE mid (r 2 - 2128#64) 8 = 0#64 ∧ readLE mid (r 2 - 2120#64) 8 = 0#64) ∧
      (readLE mid x 8 = 0#64 ∧ readLE mid (x + 8#64) 8 = 0#64 ∧
        readLE mid (x + 16#64) 8 = 0#64) ∧ readLE mid (r 2 - 2216#64) 8 = x + 24#64)
        ⟨by region, object, ⟨by rv_fact, by rv_fact⟩, ⟨by rv_fact, by rv_fact, by rv_fact⟩,
          by rv_fact⟩ ?_
  clear object code' above height fixed shown index last edge nonzero
  rintro mid ⟨stores, object, ⟨zero1, zero2⟩, empty, last⟩
  have mine : H.Owned heap (r 2 - 1051696#64) 1051696 := now.memory.over.mine _ (.head _)
  have mineUndo : H.Owned heap o.undo (24 * (o.count - 1)) := now.memory.mine _ undoMem
  have away (q : Word × Nat) (part : Part q (connectStack r)) (f : Word × Nat) (mem : f ∈ F') :
      Apart f q := (now.memory.over.away _ (.head _) f (List.mem_append_left _ mem)).mono_right part
  have awayUndo (f : Word × Nat) (mem : f ∈ F') : Apart f (x, 24) := entryIs ▸
    (now.memory.over.gap _ undoMem f mem).mono_right inside
  have calls : Part (r 2 - 68848#64, 65728) (connectStack r) := by region
  have local' : Part (r 2 - 2128#64, 24) (connectStack r) := by region
  have endPart : Part (r 2 - 2216#64, 8) (connectStack r) := by region
  -- The stores before the call.
  have still₁ : Frozen p heap mid := changes_frozen stores (by
    rv_each ⟨by region, entry.write, by region⟩)
  have step₁ : Since H [] [(r 2 - 2128#64, 24), (x, 24), (r 2 - 2216#64, 8)] 0 heap mid :=
    .changes stores (by
      rv_each ⟨taken_part mine local', taken_part mineUndo (entryIs ▸ inside),
        taken_part mine endPart⟩)
  have clear₁ : ∀ q ∈ [] ++ [(r 2 - 2128#64, 24), (x, 24), (r 2 - 2216#64, 8)], ∀ f ∈ F',
      Apart q f := by
    rw [List.nil_append]
    rv_each ⟨fun f mem => (away _ local' f mem).symm, fun f mem => (awayUndo f mem).symm,
      fun f mem => (away _ endPart f mem).symm⟩
  have view₁ := V.after now.memory.over.view step₁ still₁ (by simp) clear₁
  have through₁ : Through H (V.room (r 14)) F' _ 0 heap mid :=
    step₁.beside (V.room_after now.memory.over.view step₁ still₁ (by simp) clear₁)
  have frozen := now.memory.over.same.trans still₁
  have ranges : updateRanges v = [(r 2 - 68848#64, 65728), (x, 24)] := by
    rw [updateRanges, v2, v12, BitVec.sub_sub]
    rfl
  have owned (q : Word × Nat) (part : Part q (connectStack r)) : H.Owned mid q.1 q.2 :=
    through₁.owned (taken_part mine part) (away q part)
  have call : UpdateSite V v tx coins C.height F' mid := by
    refine ⟨by rw [v1]; decide, ?_, v12 ▸ entry, ?_, ?_, ?_, v12 ▸ empty, v11 ▸ view₁,
      v10 ▸ object, site.inverses.frozen frozen, v13, by omega, fit.some, fit.many, fit.count,
      fit.short, fit.amounts, fit.once, fun _ j lt => ?_, fun mined => absurd mined plain,
      fun _ => fresh, ?_⟩
    · rw [v2, BitVec.sub_sub]
      exact (show Owned _ _ 16 (r 2 - 68848#64, 65728) by region)
    · rw [ranges]
      rv_each ⟨owned _ calls, through₁.owned (taken_part mineUndo (entryIs ▸ inside)) awayUndo⟩
    · rw [ranges]
      rv_each ⟨away _ calls, awayUndo⟩
    · rw [v2, v12, BitVec.sub_sub]
      exact (entryOff.mono_right (show Part (r 2 - 68848#64, 65728) _ by region)).symm
    · obtain ⟨coin, -, lookup⟩ := found_coin found plain lt
      exact ⟨coin, lookup⟩
    · rw [v11]
      obtain ⟨k, room⟩ := now.memory.over.room all few
      exact ⟨k, through₁.room _ room⟩
  refine leads_handed (leads_updateCoins (now.saved.host.frozen still₁)
    (now.saved.coins.frozen still₁) cover (add.frozen frozen) (spend.frozen frozen) call)
    now.saved.host.keep ?_
  rw [v1, ranges, v11]
  rintro q out top saved - ⟨step₂, F'', G, grown, view, undo, gap⟩ still₂
  rw [v12] at undo
  rcases undo with ⟨mined, -⟩ | ⟨-, y, cs, rfl, head, coinsAt, spent⟩
  · exact absurd mined plain
  have size : cs.length = tx.body.inputs.val.length := by
    rw [Tx.spentCoins?_eq_some_iff] at spent
    have := spent.length_eq
    simpa [TxBody.spends] using this.symm
  have step : Through H (V.room (r 14)) F' [(r 2 - 68848#64, 65728), (r 2 - 2128#64, 24), (x, 24),
      (r 2 - 2216#64, 8)] (0 + updateRoom V tx) heap out := by
    refine (through₁.parts ?_).join step₂ .refl ?_
    · rv_each ⟨⟨_, .tail _ (.head _), .refl⟩, ⟨_, .tail _ (.tail _ (.head _)), .refl⟩,
        ⟨_, .tail _ (.tail _ (.tail _ (.head _))), .refl⟩⟩
    · rv_each ⟨.inl ⟨_, List.mem_append_right _ (.head _), .refl⟩,
        .inl ⟨_, List.mem_append_right _ (.tail _ (.tail _ (.head _))), .refl⟩⟩
  rw [Nat.zero_add] at step
  have copy {y : Word} {n : Nat} (part : Part (y, n) (r 2 - 2224#64, 112)) :
      Copy mid out y y n := by
    have whole : Part (r 2 - 2224#64, 112) (connectStack r) := by region
    refine step₂.copy (owned _ (part.trans whole)) (List.forall_mem_append.mpr ⟨fun f mem =>
      away _ (part.trans whole) f mem, ?_⟩)
    have gaps : ∀ q ∈ [(r 2 - 68848#64, 65728), (x, 24)], Apart q (r 2 - 2224#64, 112) := by
      rv_each ⟨by region, entryOff.mono_right whole⟩
    exact fun q mem => (gaps q mem).mono_right part
  have zeros : Copy mid out (r 2 - 2128#64) (r 2 - 2128#64) 16 := copy (by region)
  have ends : Copy mid out (r 2 - 2216#64) (r 2 - 2216#64) 8 := copy (by region)
  refine .done ⟨rfl, fun k mem => (late_call top saved k mem).trans (same k mem), by rv_fact,
    by rv_fact, F'', (y, cs), Option.some.inj (spent.symm.trans ?_), now.undone next step
      (still₁.trans still₂) (Spread.trans .refl through₁ (size ▸ grown)) view ?_
        (by rw [after]; rv_fact) ?_ (size ▸ gap)⟩
  · rwa [Tx.inputCoins?, ite_eq_right plain] at found
  · rw [entryIs]
    rv_each ⟨.inr (.inr (scratch_calls (by region))), .inr (.inr (scratch_objects (by region))),
      .inl .refl, .inr (.inl .refl)⟩
  · rw [entryIs]
    exact ⟨size ▸ head, size ▸ coinsAt⟩

end BtcLean.Impl.ISA.RV64.Chain
