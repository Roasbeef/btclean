import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinConnect
import BtcLean.Impl.ISA.RV64.Chain.Go.Stay

/-!
  # A call of btcd's connectTransaction on RV64

  Two functions call `connectTransaction` for each transaction of a block.

  Checked claims:
  * `leads_callConnect`: the call as a step of its caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation} {r : Nat → Word}
  {m m' : Memory} {sp v b p h : Word} {depth k n i e height : Nat}
  {w l new hs zs ks : List (Word × Nat)} {bs : List Word} {txs : List Tx} {tx : Tx}
  {t : CoinTable} {c : List Coin} {post : State → Prop}

/-- What the caller knows after the call. The ranges `ks` stay as they are. -/
def ConnectedCall (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (sp : Word)
    (l hs zs ks : List (Word × Nat)) (m : Memory) (p : Word) (bs : List Word) (txs : List Tx)
    (h : Word) (N : Nat) (c : List Coin) (e : Nat) (out : Option (CoinTable × List Coin))
    (q : Nat → Word) (heap : Memory) : Prop :=
  Pool G S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ ∃ hs' t' c',
    BlockCoins G S V heap p bs txs hs' t' N ∧ SpentAt G S heap h zs c' e ∧
    Pool G S A sp l (hs' ++ zs) heap ∧ (∀ s ∈ hs' ++ zs, Away s ks) ∧
    (∀ s ∈ hs' ++ zs, Fresh G A.mem heap (hs ++ zs) s) ∧ (∀ s ∈ hs', Away s zs) ∧
    match out with
    | none => q 10 ≠ 0#64
    | some (x, y) => q 10 = 0#64 ∧ q 11 = 0#64 ∧ t' = x ∧ c' = c ++ y

/-- `connectTransaction` for the transaction with the number `i`. -/
theorem leads_callConnect (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l (hs ++ zs) m)
    (other : Pool G S A sp l ks m) (off : ∀ s ∈ hs ++ zs, Away s ks) (far : ∀ s ∈ hs, Away s zs)
    (code : CoinCode G.p m') (coins : BlockCoins G S V m' p bs txs hs t n)
    (spent : SpentAt G S m' h zs c ((spentBy tx).length + e)) (one : bs[i]? = some b)
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (many : tx.body.inputs.val.length < 2 ^ 31) (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (low : height < 2 ^ 31) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread) (at10 : r 10 = v)
    (at11 : r 11 = b) (at_ : r 12 = BitVec.ofNat 64 height) (at13 : r 13 = h)
    (deep : G.deep + 768 ≤ depth) (sub : Covered [(sp + 8#64, 32)] w)
    (use : Covered [(sp + 8#64, 32)] l) (inner : Covered w l) (own : Covered [(v, 8)] l)
    (cheap : connectTxCost G V tx n ≤ k)
    (args : Owned G.p.readable G.p.writable 8 (sp + 8#64, 32))
    (view : Shown G.p.readable 8 (v, 8)) (map : readLE m' v 8 = p)
    (clear : Away (sp + 8#64, 32) [(v, 8)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - connectTxCost G V tx n) heap →
      Still S.I S.start heap → Spares l [(sp + 8#64, 32)] m' heap →
      ConnectedCall G S V A sp l hs zs ks m p bs txs h (n + tx.body.outputs.val.length) c e
        (t.connectTx? height tx) q heap → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64CoinConnectBase, r, m'⟩ post := by
  subst top at10 at11 at13
  have ready := now.ready_pool pool stores link rfl thread sub use own deep cheap
    ⟨by simpa using clear, trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 32)]) (cost := connectTxCost G V tx n)
    (out := fun q heap => ConnectResult G S V m' p bs txs hs zs (r 13)
      (n + tx.body.outputs.val.length) c e (t.connectTx? height tx) q heap ∧
      ∀ s ∈ zs, Fresh G m' heap zs s) now pool other off
    ((leads_coinConnect lib gl code ready pool.able (fun s mem q one x hit other' => ?_) far args
      view map coins spent one two small many few short at_ low).mono fun t back =>
        { back with out := ⟨back.out, back.stay (sp := r 2)
          (fun s mem => pool.able s (List.mem_append_right _ mem)) fun s mem =>
            ready.shown s (List.mem_append_right _ (List.mem_append_right _ mem))⟩ })
    stores rfl thread sub use inner cheap
    fun q heap top thread was after still spares out frozen => ?_
  · obtain ⟨u, two, part⟩ := own q one
    exact pool.away s mem u two x hit (part x other')
  · obtain ⟨renew, other, same, ⟨hs', t', c', coins, spent, fresh, far, result⟩, stay⟩ := out
    obtain ⟨pool, off, fresh⟩ := renew (hs' ++ zs) fun s mem => (List.mem_append.mp mem).elim
      (fun mem => (fresh s mem).more fun _ => List.mem_append_left _)
      fun mem => (stay s mem).more fun _ => List.mem_append_right _
    exact next q heap top thread was after still spares ⟨other, same, hs', t', c', coins, spent,
      pool, off, fresh, far, result⟩ frozen

end BtcLean.Impl.ISA.RV64.Chain
