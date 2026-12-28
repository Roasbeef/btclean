import BtcLean.Impl.ISA.X86.Chain.Go.BlockCoins
import BtcLean.Impl.ISA.X86.Chain.Go.IdsAt

/-!
  # Calls that look at the coins and the ids of a block on x86-64

  Checked claims:
  * `leads_hasCoin`: `mapaccess2` says whether the view has an entry for an outpoint. The entry
    may be a nil pointer.
  * `leads_coinId`: the method Hash for one of the transactions of the block.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView Fresh Given Now Pool boxCells
  keyAt spendKey)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open Wide BtcLean.Impl.ISA.X86.Chain

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation} {m m' : Memory}
  {r : Nat → Word} {p b sp : Word} {bs : List Word} {txs : List Tx} {t : CoinTable}
  {n i depth k : Nat} {tx : Tx} {o : OutPoint} {hs ks w l new : List (Word × Nat)}
  {post : State → Prop}
  {g : Flags} {fs : Word}

/-- `mapaccess2` says whether the view has an entry for an outpoint. -/
theorem leads_hasCoin (lib : CoinMapLibrary G V) (now : Now G.base S A sp depth w l new k m)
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
        (q 3).setWidth 8 = (if (t o).isSome then 1#8 else 0#8) →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x411140#64, r, g, m', fs⟩ post := by
  replace coins := coins.same lib fun s mem => pool.same inner stores s (List.mem_append_left _ mem)
  obtain ⟨_, vs, rfl, ⟨ms, es, f, rfl, table⟩, ids, beside⟩ := coins
  have eq : ms ++ es ++ (boxCells bs ++ vs) ++ ks = ms ++ (es ++ (boxCells bs ++ vs) ++ ks) := by
    simp only [List.append_assoc]
  refine leads_coinHas lib now (eq ▸ pool) table.map type stores link high clear forward low_zero
    high_zero top thread deep sub use inner own shown key far
    fun q g heap top same forward was after still spares out frozen => ?_
  obtain ⟨pool', bytes, -, -, some⟩ := out
  rw [← eq] at pool' bytes
  refine next q g heap top same forward was after still spares ⟨pool', bytes, some.trans ?_⟩ frozen
  have keys := table.keys o
  cases one : f (spendKey o) with
  | none => rw [keys.mp one]; rfl
  | some a =>
    cases two : t o with
    | none => exact absurd (keys.mpr two) (by simp [one])
    | some e => rfl

/-- The method Hash returns the id of the transaction with the number `i`. It may fill the
cache. The ranges `ks` stay as they are. -/
theorem leads_coinId (lib : CoinMapLibrary G V) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l hs m) (other : Pool G.base S A sp l ks m)
    (far : ∀ s ∈ hs, Away s ks)
    (coins : BlockCoins G.base S V m p bs txs hs t n) (rt : Runtime G)
    (msg : MessageLibrary G) (types : BtcdTypes S) (types' : MerkleTypes S)
    (code : Linked G.p BtcdMerkleAMD64.image m')
    (sizes : Linked G.p BtcdSizesAMD64.image m') (one : bs[i]? = some (r 0))
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 8)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : G.deep + 248 ≤ depth) (sub : Covered [(sp + 8#64, 8)] w)
    (use : Covered [(sp + 8#64, 8)] l) (inner : Covered w l)
    (own' : Covered [(sp, 8)] l) (cheap : idCost G tx ≤ k)
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 8))
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - idCost G tx) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 8)] m' heap →
      Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ hs',
        BlockCoins G.base S V heap p bs txs hs' t n ∧ Pool G.base S A sp l hs' heap ∧
          (∀ s ∈ hs', Away s ks) ∧ (∀ s ∈ hs', Fresh G.base A.mem heap hs s) ∧
          (q 0, 32) ∈ hs') ∧ Shown (reads G.p) 1 (q 0, 32) ∧
        Symbolic.Bytes heap (q 0) tx.txid.bytes → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64TxHashBase, r, g, m', fs⟩ post := by
  obtain ⟨cs, vs, rfl, coins, ids, beside⟩ := coins
  have left := pool.split.1
  refine leads_askId now pool.split.2 (left.join other) (fun s mem t one =>
      (List.mem_append.mp one).elim (fun one => (beside t one s mem).symm)
        (far s (List.mem_append_right _ mem) t))
    ids rt msg types types' code sizes one two small stores link high clear forward low_zero
    high_zero top thread deep sub use inner own' cheap spill
    fun q g heap top same forward was after still spares out frozen => ?_
  obtain ⟨others, bytes, ⟨more, ids, ⟨mine, away, fresh⟩, mem⟩, shown, value⟩ := out
  refine next q g heap top same forward was after still spares ⟨others.split.2,
    fun s mem => bytes s (List.mem_append_right _ mem), ⟨cs ++ (boxCells bs ++ (vs ++ more)),
      ⟨cs, vs ++ more, rfl, coins.same lib fun s mem => bytes s (List.mem_append_left _ mem), ids,
        fun s mem t one => (away t one s (List.mem_append_left _ mem)).symm⟩,
      others.split.1.join mine, fun s mem => ?_, fun s mem => ?_,
      List.mem_append_right _ (List.mem_append_right _ mem)⟩, shown, value⟩ frozen
  · exact (List.mem_append.mp mem).elim (fun mem => far s (List.mem_append_left _ mem))
      fun mem t one => away s mem t (List.mem_append_right _ one)
  · rcases List.mem_append.mp mem with mem | mem
    · exact (pool.fresh A.mem s (List.mem_append_left _ mem)).last (others.split.1.held s mem)
    · exact (fresh s mem).more fun _ => List.mem_append_right _

end BtcLean.Impl.ISA.X86.Go
