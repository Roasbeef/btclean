import BtcLean.Impl.ISA.X86.Chain.BtcdCoinConnect
import BtcLean.Impl.ISA.X86.Chain.Go.Stay

/-!
  # A call of btcd's connectTransaction on x86-64

  Two functions call `connectTransaction` for each transaction of a block.

  Checked claims:
  * `leads_callConnect`: the call as a step of its caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView Fresh Given Now Pool SpentAt)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation} {r : Nat → Word}
  {m m' : Memory} {sp v b p h : Word} {depth k n i e height : Nat}
  {w l new hs zs ks : List (Word × Nat)} {bs : List Word} {txs : List Tx} {tx : Tx}
  {t : CoinTable} {c : List Coin} {post : State → Prop}
  {g : Flags} {fs : Word}

/-- What the caller knows after the call. The ranges `ks` stay as they are. -/
def ConnectedCall (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (sp : Word)
    (l hs zs ks : List (Word × Nat)) (m : Memory) (p : Word) (bs : List Word) (txs : List Tx)
    (h : Word) (N : Nat) (c : List Coin) (e : Nat) (out : Option (CoinTable × List Coin))
    (q : Nat → Word) (heap : Memory) : Prop :=
  Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ ∃ hs' t' c',
    BlockCoins G.base S V heap p bs txs hs' t' N ∧ SpentAt G.base S heap h zs c' e ∧
    Pool G.base S A sp l (hs' ++ zs) heap ∧ (∀ s ∈ hs' ++ zs, Away s ks) ∧
    (∀ s ∈ hs' ++ zs, Fresh G.base A.mem heap (hs ++ zs) s) ∧ (∀ s ∈ hs', Away s zs) ∧
    match out with
    | none => q 0 ≠ 0#64
    | some (x, y) => q 0 = 0#64 ∧ q 3 = 0#64 ∧ t' = x ∧ c' = c ++ y

/-- `connectTransaction` for the transaction with the number `i`. -/
theorem leads_callConnect (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (now : Now G.base S A sp depth w l new k m) (pool : Pool G.base S A sp l (hs ++ zs) m)
    (other : Pool G.base S A sp l ks m) (off : ∀ s ∈ hs ++ zs, Away s ks)
    (far : ∀ s ∈ hs, Away s zs)
    (code : CoinCode G m') (coins : BlockCoins G.base S V m p bs txs hs t n)
    (spent : SpentAt G.base S m h zs c ((spentBy tx).length + e)) (one : bs[i]? = some b)
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (many : tx.body.inputs.val.length < 2 ^ 31) (few : tx.body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ tx.body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (low : height < 2 ^ 31) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 32)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread) (at10 : r 0 = v)
    (at11 : r 3 = b) (at_ : r 1 = BitVec.ofNat 64 height) (at13 : r 7 = h)
    (deep : G.deep + 816 ≤ depth) (sub : Covered [(sp + 8#64, 32)] w)
    (use : Covered [(sp + 8#64, 32)] l) (inner : Covered w l) (own : Covered [(v, 8)] l)
    (own' : Covered [(sp, 8)] l)
    (cheap : connectTxCost G V tx n ≤ k)
    (args : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 32))
    (view : Shown (reads G.p) 8 (v, 8)) (map : readLE m' v 8 = p)
    (beside : Away (sp + 8#64, 32) [(v, 8)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - connectTxCost G V tx n) heap →
      Still S.I S.start heap → Spares l [(sp + 8#64, 32)] m' heap →
      ConnectedCall G S V A sp l hs zs ks m p bs txs h (n + tx.body.outputs.val.length) c e
        (t.connectTx? height tx) q heap → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64CoinConnectBase, r, g, m', fs⟩ post := by
  subst top at10 at11 at13
  replace coins := coins.same lib.maps fun s mem =>
    pool.same inner stores s (List.mem_append_left _ mem)
  replace spent := spent.same fun s mem =>
    pool.same inner stores s (List.mem_append_right _ mem)
  have wide : Covered [(r 4, 8), (r 0, 8)] l := List.forall_mem_cons.mpr ⟨own' _ (.head _), own⟩
  have ready := ready_pool now pool stores link high clear forward low_zero high_zero rfl
    thread sub use own deep cheap ⟨by simpa using beside, trivial⟩
  refine leads_renew (rs := [(r 4 + 8#64, 32)]) (cost := connectTxCost G V tx n) (out := fun q heap =>
    ConnectResult G S V m' p bs txs hs zs (r 7) (n + tx.body.outputs.val.length) c e
      (t.connectTx? height tx) q heap ∧ ∀ s ∈ zs, Fresh G.base m' heap zs s) now pool other off
    ((leads_coinConnect lib gl code ready pool.able (pool.less wide).away far args
      view map coins spent one two small many few short at_ low).mono fun t back =>
        { back with out := ⟨back.out, back.stay (sp := r 4)
          (fun s mem => pool.able s (List.mem_append_right _ mem)) fun s mem =>
            ready.shown s (List.mem_append_right _ (List.mem_append_right _ mem))⟩ })
    stores rfl sub use inner cheap
    fun q g heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, other, bytes, ⟨hs', t', c', coins, spent, fresh, far, result⟩, stay⟩ := out
  obtain ⟨pool, off, fresh⟩ := renew (hs' ++ zs) fun s mem => (List.mem_append.mp mem).elim
    (fun mem => (fresh s mem).more fun _ => List.mem_append_left _)
    fun mem => (stay s mem).more fun _ => List.mem_append_right _
  exact next q g heap top same forward was after still spares ⟨other, bytes, hs', t', c', coins,
    spent, pool, off, fresh, far, result⟩ frozen

end BtcLean.Impl.ISA.X86.Chain
