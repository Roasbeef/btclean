import BtcLean.Impl.ISA.RV64.Chain.Go.BlockCoins

/-!
  # Calls that look at the coins and the ids of a block on RV64

  Checked claims:
  * `leads_hasCoin`: `mapaccess2` says whether the view has an entry for an outpoint. The entry
    may be a nil pointer.
  * `leads_coinId`: the method Hash for one of the transactions of the block.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open Wide BtcLean.Impl.ISA.RV64.Chain

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation} {m m' : Memory}
  {r : Nat → Word} {p b sp : Word} {bs : List Word} {txs : List Tx} {t : CoinTable}
  {n i depth k : Nat} {tx : Tx} {o : OutPoint} {hs ks w l new : List (Word × Nat)}
  {post : State → Prop}

/-- `mapaccess2` says whether the view has an entry for an outpoint. -/
theorem leads_hasCoin (lib : CoinMapLibrary G V) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l (hs ++ ks) m) (coins : BlockCoins G S V m' (r 11) bs txs hs t n)
    (type : r 10 = coinMapType) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (inner : Covered w l) (own : Covered [(r 12, 36)] l)
    (shown : Shown G.p.readable 1 (r 12, 36)) (key : keyAt m' (r 12) 36 = spendKey o)
    (far : Away (sp + 8#64, 24) [(r 12, 36)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new k heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Pool G S A sp l (hs ++ ks) heap ∧ (∀ s ∈ hs ++ ks, Same s m heap) ∧
        q 11 = (if (t o).isSome then 1#64 else 0#64) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x1d390#64, r, m'⟩ post := by
  obtain ⟨_, vs, rfl, ⟨ms, es, f, rfl, table⟩, ids, clear⟩ := coins
  have eq : ms ++ es ++ (boxCells bs ++ vs) ++ ks = ms ++ (es ++ (boxCells bs ++ vs) ++ ks) := by
    simp only [List.append_assoc]
  refine leads_coinHas lib now (eq ▸ pool) table.map type stores link top thread deep sub use
    inner own shown key far fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨pool', bytes, -, -, some⟩ := out
  rw [← eq] at pool' bytes
  refine next q heap top thread was after still spares ⟨pool', bytes, some.trans ?_⟩ frozen
  have keys := table.keys o
  cases one : f (spendKey o) with
  | none => rw [keys.mp one]; rfl
  | some a =>
    cases two : t o with
    | none => exact absurd (keys.mpr two) (by simp [one])
    | some e => rfl

/-- The method Hash returns the id of the transaction with the number `i`. It may fill the
cache. The ranges `ks` stay as they are. -/
theorem leads_coinId (lib : CoinMapLibrary G V) (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l hs m) (other : Pool G S A sp l ks m) (far : ∀ s ∈ hs, Away s ks)
    (coins : BlockCoins G S V m p bs txs hs t n) (rt : Runtime G)
    (msg : MessageLibrary G) (types : BtcdTypes S) (types' : MerkleTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m') (code : Linked G.p BtcdMerkleRV64.image m')
    (sizes : Linked G.p BtcdSizesRV64.image m') (one : bs[i]? = some (r 10))
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep + 240 ≤ depth) (sub : Covered [(sp + 8#64, 8)] w)
    (use : Covered [(sp + 8#64, 8)] l) (inner : Covered w l) (cheap : idCost G tx ≤ k)
    (spill : Owned G.p.readable G.p.writable 8 (sp + 8#64, 8))
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - idCost G tx) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 8)] m' heap →
      Pool G S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ hs',
        BlockCoins G S V heap p bs txs hs' t n ∧ Pool G S A sp l hs' heap ∧
          (∀ s ∈ hs', Away s ks) ∧ (∀ s ∈ hs', Fresh G A.mem heap hs s) ∧
          (q 10, 32) ∈ hs') ∧ Shown G.p.readable 1 (q 10, 32) ∧
        Symbolic.Bytes heap (q 10) tx.txid.bytes → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64TxHashBase, r, m'⟩ post := by
  obtain ⟨cs, vs, rfl, coins, ids, clear⟩ := coins
  have start := pool.same inner stores
  have left := pool.split.1
  refine leads_askId now pool.split.2 (left.join other) (fun s mem t one =>
      (List.mem_append.mp one).elim (fun one => (clear t one s mem).symm)
        (far s (List.mem_append_right _ mem) t))
    (ids.same fun s mem => start s (List.mem_append_right _ mem)) rt msg types types' jumps code
    sizes one two small stores link top thread deep sub use inner cheap spill
    fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨others, bytes, ⟨more, ids, ⟨mine, away, fresh⟩, mem⟩, shown, value⟩ := out
  refine next q heap top thread was after still spares ⟨others.split.2,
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

end BtcLean.Impl.ISA.RV64.Go
