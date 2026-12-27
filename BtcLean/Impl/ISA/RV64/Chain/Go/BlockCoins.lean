import BtcLean.Impl.ISA.RV64.Chain.Go.CoinsAt
import BtcLean.Impl.ISA.RV64.Chain.Go.IdsAt

/-!
  # The coins of a view next to the ids of a block

  A function that connects the transactions of a block changes the map of the view, its
  entries and the cached ids. One list has all these ranges here.

  Checked claims:
  * `BlockCoins.same`: the coins and the ids stay while their memory does.
  * `BlockCoins.box`: one transaction of the block.
  * `leads_findCoin`: `mapaccess1` finds the entry of an outpoint.
  * `CoinsAt.found`: a change of this entry changes only one coin.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules
open Wide

/-- The map at `p` has the entries of the table `t`, and the structures at `bs` have the
transactions `txs` and their ids. All parts that can change lie in the ranges `hs`. -/
def BlockCoins (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p : Word)
    (bs : List Word) (txs : List Tx) (hs : List (Word × Nat)) (t : CoinTable) (n : Nat) : Prop :=
  ∃ cs vs, hs = cs ++ (boxCells bs ++ vs) ∧ CoinsIn G S V m p cs t n ∧
    IdsAt G S m bs vs txs ∧ ∀ s ∈ cs, Away s (boxCells bs ++ vs)

variable {G : Program} {S : Given} {V : CoinMapView} {m heap : Memory} {p b : Word}
  {bs : List Word} {txs : List Tx} {hs : List (Word × Nat)} {t : CoinTable} {n i : Nat} {tx : Tx}

/-- The coins and the ids stay while their memory does. -/
theorem BlockCoins.same (lib : CoinMapLibrary G V) (h : BlockCoins G S V m p bs txs hs t n)
    (same : ∀ s ∈ hs, Same s m heap) : BlockCoins G S V heap p bs txs hs t n := by
  obtain ⟨cs, vs, rfl, coins, ids, far⟩ := h
  exact ⟨cs, vs, rfl, coins.same lib fun s mem => same s (List.mem_append_left _ mem),
    ids.same fun s mem => same s (List.mem_append_right _ mem), far⟩

/-- The number of keys is a bound. -/
theorem BlockCoins.grow {n' : Nat} (lib : CoinMapLibrary G V)
    (h : BlockCoins G S V m p bs txs hs t n) (le : n ≤ n') :
    BlockCoins G S V m p bs txs hs t n' := by
  obtain ⟨cs, vs, eq, coins, ids, far⟩ := h
  exact ⟨cs, vs, eq, coins.grow lib le, ids, far⟩

/-- One transaction of the block. -/
theorem BlockCoins.box (h : BlockCoins G S V m p bs txs hs t n) (one : bs[i]? = some b)
    (two : txs[i]? = some tx) : BoxAt G S b tx := by
  obtain ⟨_, _, _, _, ids, _⟩ := h
  exact ids.box one two

/-- The pointer `a` is what btcd finds for the outpoint `o`. It is nil if the view has no entry.
Otherwise it points to the entry, and nothing else depends on the bytes of the entry. -/
def FoundCoin (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p : Word) (bs : List Word)
    (txs : List Tx) (hs : List (Word × Nat)) (t : CoinTable) (n : Nat) (o : OutPoint) (a : Word) :
    Prop :=
  match t.entry o with
  | none => a = 0#64
  | some c => (a, 40) ∈ hs ∧ CoinEntryAt G S m a c ∧ ∀ heap c',
      (∀ s ∈ hs, Apart s (a, 40) → Same s m heap) → CoinEntryAt G S heap a c' →
      BlockCoins G S V heap p bs txs hs (Function.update t o (some (some c'))) n

variable {o : OutPoint}

/-- What the map gives for an outpoint. -/
theorem CoinsAt.found {ms es : List (Word × Nat)} {vs : List (Word × Nat)}
    {f : List (BitVec 8) → Option Word} (lib : CoinMapLibrary G V)
    (table : CoinsAt G S V m p ms es f t n) (ids : IdsAt G S m bs vs txs)
    (far : ∀ s ∈ ms ++ es, Away s (boxCells bs ++ vs)) :
    FoundCoin G S V m p bs txs (ms ++ es ++ (boxCells bs ++ vs)) t n o
      ((f (spendKey o)).getD 0#64) := by
  have look := table.look o
  unfold FoundCoin
  cases entry : t.entry o with
  | none =>
    rw [entry] at look
    exact look
  | some c =>
    rw [entry] at look
    obtain ⟨mem, at_, here⟩ := look
    refine ⟨List.mem_append_left _ (List.mem_append_right _ mem), here, fun heap c' same new =>
      ⟨ms ++ es, vs, rfl, ⟨ms, es, f, rfl, table.replace lib at_ new (fun s one => ?_)
        fun s one => ?_⟩, ids.same fun s one => ?_, far⟩⟩
    · exact same s (List.mem_append_left _ (List.mem_append_left _ one)) (table.far s one _ mem)
    · exact same s (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_erase one)))
        (table.beside mem s one).symm
    · exact same s (List.mem_append_right _ one)
        (far _ (List.mem_append_right _ mem) s one).symm

/-- What btcd has found stays while the coins and the ids do. -/
theorem FoundCoin.same {a : Word} (h : FoundCoin G S V m p bs txs hs t n o a)
    (same : ∀ s ∈ hs, Same s m heap) : FoundCoin G S V heap p bs txs hs t n o a := by
  unfold FoundCoin at *
  cases entry : t.entry o with
  | none =>
    rw [entry] at h
    exact h
  | some c =>
    rw [entry] at h
    obtain ⟨mem, here, set⟩ := h
    exact ⟨mem, here.same (same _ mem), fun last c' other new =>
      set last c' (fun s one off => same_trans (same s one) (other s one off)) new⟩

/-- `mapaccess1` looks for the entry of an outpoint. -/
theorem leads_findCoin {A : Activation} {sp : Word} {depth k : Nat}
    {w l new ks : List (Word × Nat)} {m' : Memory} {r : Nat → Word} {post : State → Prop}
    (lib : CoinMapLibrary G V) (now : Now G S A sp depth w l new k m)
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
        BlockCoins G S V heap (r 11) bs txs hs t n ∧ Shown G.p.readable 8 (q 10, 8) ∧
        (∃ a, readLE heap (q 10) 8 = a ∧
          FoundCoin G S V heap (r 11) bs txs hs t n o a) →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x1d118#64, r, m'⟩ post := by
  have whole := coins
  obtain ⟨_, vs, rfl, ⟨ms, es, f, rfl, table⟩, ids, clear⟩ := coins
  have eq : ms ++ es ++ (boxCells bs ++ vs) ++ ks = ms ++ (es ++ (boxCells bs ++ vs) ++ ks) := by
    simp only [List.append_assoc]
  refine leads_coinFind lib now (eq ▸ pool) table.map type stores link top thread deep sub use
    inner own shown key far fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨pool', bytes, slot, value⟩ := out
  rw [← eq] at pool' bytes
  have same : ∀ s ∈ ms ++ es ++ (boxCells bs ++ vs), Same s m' heap := fun s mem x hit =>
    (bytes s (List.mem_append_left _ mem) x hit).trans
      (pool.same inner stores s (List.mem_append_left _ mem) x hit).symm
  exact next q heap top thread was after still spares ⟨pool', bytes, whole.same lib same, slot, _,
    value, (table.found lib ids clear).same same⟩ frozen

end BtcLean.Impl.ISA.RV64.Go
