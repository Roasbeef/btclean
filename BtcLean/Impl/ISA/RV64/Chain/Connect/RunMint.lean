import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins
import BtcLean.Impl.ISA.RV64.Chain.Connect.LiteralLast
import BtcLean.Impl.ISA.RV64.Chain.Connect.Parts
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunSite

/-!
# The coins of the coinbase in the loop of `ConnectBlock`

Checked claims:

* `runMint`: the function adds the coins of the first transaction to the view.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u w : Nat → Word} {cell a b : Word} {C : ConnectContext} {K : ScriptCaches p H}
  {F F' : List (Word × Nat)} {coins : UtxoSet} {o : RunOwn} {used len fees cost total : Nat}
  {txs : List Tx} {tx : Tx} {e : Word × BlockHeader} {rest : Branch} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The call of `UpdateCoins` for the first transaction. The coinbase spends no coins, and its undo
data is a local vector that stays empty. -/
theorem runMint (cover : lib.Covers (heapLibrary H)) (add : AddsCoins V lib m)
    (spend : SpendsCoins V lib m) (site : RunSite p lib r C txs e rest b m) (fit : TxFit tx)
    (object : TxAt p a tx heap) (mined : tx.Coinbase)
    (none : ∀ o ∈ tx.body.spends, coins.lookup o = Option.none)
    (all : ∃ k, V.room (r 14) m (k + total)) (few : used + updateRoom V tx ≤ total)
    (same : Keeps lateKept w u)
    (now : RunState V lib cell r C K F m a 0 cost fees coins used F' o len u heap) :
    Leads p lib ⟨coreRV64ConnectBlockBase + 2476#64, w, heap⟩ fun t =>
      t.pc = coreRV64ConnectBlockBase + 2554#64 ∧ Keeps lateKept t.regs u ∧
        readLE t.mem (r 2 - 2128#64) 8 = 0#64 ∧ readLE t.mem (r 2 - 2120#64) 8 = 0#64 ∧ ∃ F'',
          RunState V lib cell r C K F m a 0 cost fees
            (coins.applyCore (tx.blockProvenance C.height) tx.body) (used + updateRoom V tx) F'' o
              len u t.mem := by
  have stack := site.stack
  obtain ⟨u2, u8, u9, u21, u24, u26, kept⟩ := id now.regs
  have index := now.numbers.index
  have above := (site.branch.frozen now.memory.over.same).1
  have height := above.height
  rw [← site.tip, ← site.tall] at height
  obtain ⟨shown, fixed⟩ : Given p 8 (r 13, 28) := by rw [site.tip]; exact above.links
  have low := site.low
  have tall := site.tall
  have code' := connectSpends_loaded (now.saved.code .connectBlock)
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 2128#64, 24)] heap mid ∧
    TxAt p a tx mid ∧ readLE mid (r 2 - 2128#64) 8 = 0#64 ∧ readLE mid (r 2 - 2120#64) 8 = 0#64 ∧
      readLE mid (r 2 - 2112#64) 8 = 0#64 ∧ readLE mid (r 13 + 24#64) 4 = BitVec.ofNat 64 C.height)
        ⟨by region, object, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  clear object code' above height fixed index
  rintro mid ⟨stores, object, zero1, zero2, zero3, height⟩
  replace now := now.stores (w := u) stores (changes_frozen stores (by simpa using by region))
    (List.forall_mem_singleton.mpr (scratch_objects (by region))) fun _ _ => rfl
  clear stores
  have scans := connectScans_loaded (now.saved.code .connectBlock)
  rv_run scans
  have code' := connectSpends_loaded (now.saved.code .connectBlock)
  rv_run code'
  rw [sext_word (n := C.height) (by omega)]
  refine name_regs fun v regs' => ?_
  have v1 : v 1 = coreRV64ConnectBlockBase + 2554#64 := by subst regs'; rfl
  have v2 : v 2 = r 2 - 3120#64 := by subst regs'; rv_fact
  have v10 : v 10 = a := by subst regs'; rv_fact
  have v11 : v 11 = r 14 := by subst regs'; rv_fact
  have v12 : v 12 = r 2 - 2128#64 := by subst regs'; rv_fact
  have v13 : v 13 = BitVec.ofNat 64 C.height := by subst regs'; rv_fact
  replace same : Keeps lateKept v u := by
    subst regs'
    clear u2 u8 u9 u21 u24 u26 kept v2 v10 v11 v12 v13
    rv_keeps
  clear regs' u2 u8 u9 u21 u24 u26 kept
  have mine : H.Owned mid (r 2 - 1051696#64) 1051696 := now.memory.over.mine _ (.head _)
  have frozen := now.memory.over.same
  have ranges : updateRanges v = [(r 2 - 68848#64, 65728), (r 2 - 2128#64, 24)] := by
    rw [updateRanges, v2, v12, BitVec.sub_sub]
    rfl
  have calls : Part (r 2 - 68848#64, 65728) (connectStack r) := by region
  have local' : Part (r 2 - 2128#64, 24) (connectStack r) := by region
  have call : UpdateSite V v tx coins C.height F' mid := by
    refine ⟨by rw [v1]; decide, ?_, ?_, ?_, ?_, ?_, ?_, v11 ▸ now.memory.over.view, v10 ▸ object,
      site.inverses.frozen frozen, v13, by omega, fit.some, fit.many, fit.count, fit.short,
      fit.amounts, fit.once, fun plain => absurd mined plain, fun _ => none,
      fun plain => absurd mined plain, v11 ▸ now.memory.over.room all few⟩
    · rw [v2, BitVec.sub_sub]
      exact (show Owned _ _ 16 (r 2 - 68848#64, 65728) by region)
    · rw [v12]
      region
    · rw [ranges]
      rv_each ⟨taken_part mine calls, taken_part mine local'⟩
    · rw [ranges]
      have away (q : Word × Nat) (part : Part q (connectStack r)) (f : Word × Nat) (mem : f ∈ F') :
          Apart f q := (now.memory.over.away _ (.head _) f (List.mem_append_left _ mem)).mono_right
        part
      rv_each ⟨away _ calls, away _ local'⟩
    · rw [v2, v12, BitVec.sub_sub]
      exact (show Apart (r 2 - 68848#64, 65728) _ by region)
    · rw [v12]
      exact ⟨zero1, by rv_fact, by rv_fact⟩
  refine leads_handed (leads_updateCoins now.saved.host now.saved.coins cover (add.frozen frozen)
    (spend.frozen frozen) call) now.saved.host.keep ?_
  rw [v1, ranges, v11]
  rintro q out top saved - ⟨step, F'', G, grown, view, undo, gap⟩ still
  rw [v12] at undo
  rcases undo with ⟨-, rfl, empty, empty', -⟩ | ⟨plain, -⟩
  · rw [List.append_nil] at grown
    refine .done ⟨rfl, fun k mem => (late_call top saved k mem).trans (same k mem), empty,
      by rv_fact, F'', now.call step still grown view ?_ fun _ _ => rfl⟩
    rv_each ⟨scratch_calls (by region), scratch_objects (by region)⟩
  · exact absurd mined plain

end BtcLean.Impl.ISA.RV64.Chain
