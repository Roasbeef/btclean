import BtcLean.Impl.ISA.RV64.Chain.Go.BlockCoins
import BtcLean.Impl.ISA.X86.Chain.Go.CoinMap

/-!
  # Finding a coin of a view on x86-64

  The ranges of the coins and of the ids of a block are the same as on RV64.

  Checked claims:
  * `leads_findCoin`: `mapaccess1` finds the entry of an outpoint.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView FoundCoin Given Now Pool boxCells
  keyAt spendKey)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic BlockRules
open Wide

variable {G : Program} {S : Given} {V : CoinMapView} {m : Memory} {bs : List Word}
  {txs : List Tx} {hs : List (Word × Nat)} {t : CoinTable} {n : Nat} {o : OutPoint}
  {g : Flags} {fs : Word}

/-- `mapaccess1` looks for the entry of an outpoint. -/
theorem leads_findCoin {A : Activation} {sp : Word} {depth k : Nat}
    {w l new ks : List (Word × Nat)} {m' : Memory} {r : Nat → Word} {post : State → Prop}
    (lib : CoinMapLibrary G V) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l (hs ++ ks) m)
    (coins : BlockCoins G.base S V m (r 3) bs txs hs t n)
    (type : r 0 = coinMapType) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 24)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(r 1, 36)] l)
    (shown : Shown (reads G.p) 1 (r 1, 36)) (key : keyAt m' (r 1) 36 = spendKey o)
    (far : Away (sp + 8#64, 24) [(r 1, 36)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G.base S A sp l (hs ++ ks) heap ∧ (∀ s ∈ hs ++ ks, Same s m heap) ∧
        BlockCoins G.base S V heap (r 3) bs txs hs t n ∧ Shown (reads G.p) 8 (q 0, 8) ∧
        (∃ a, readLE heap (q 0) 8 = a ∧
          FoundCoin G.base S V heap (r 3) bs txs hs t n o a) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x410b20#64, r, g, m', fs⟩ post := by
  replace coins := coins.same lib fun s mem => pool.same inner stores s (List.mem_append_left _ mem)
  have whole := coins
  obtain ⟨_, vs, rfl, ⟨ms, es, f, rfl, table⟩, ids, beside⟩ := coins
  have eq : ms ++ es ++ (boxCells bs ++ vs) ++ ks = ms ++ (es ++ (boxCells bs ++ vs) ++ ks) := by
    simp only [List.append_assoc]
  refine leads_coinFind lib now (eq ▸ pool) table.map type stores link high clear forward low_zero
    high_zero top thread deep sub use inner own shown key far
    fun q g heap top kept forward was after still spares out frozen => ?_
  obtain ⟨pool', bytes, slot, value⟩ := out
  rw [← eq] at pool' bytes
  have same : ∀ s ∈ ms ++ es ++ (boxCells bs ++ vs), Same s m' heap := fun s mem x hit =>
    (bytes s (List.mem_append_left _ mem) x hit).trans
      (pool.same inner stores s (List.mem_append_left _ mem) x hit).symm
  exact next q g heap top kept forward was after still spares ⟨pool', bytes,
    whole.same lib same, slot, _, value, (table.found lib ids beside).same same⟩ frozen

end BtcLean.Impl.ISA.X86.Go
