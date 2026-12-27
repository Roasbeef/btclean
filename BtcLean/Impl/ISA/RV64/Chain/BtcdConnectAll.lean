import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectEach

/-!
  # Connecting the transactions of a block to a coin view of btcd on RV64

  Checked claims:
  * `leads_coinConnectAll`: `(*UtxoViewpoint).connectTransactions` connects the transactions one
    after the other and stores the hash of the block, or it returns an error because an entry is
    missing.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {n height e : Nat} {p : Word} {hs zs vs : List (Word × Nat)} {bs : List Word} {B : BtcLean.Block}
  {t : CoinTable} {c : List Coin}

/-- The result of connecting a block to the view at `v`. The block is at `b`, and the pointer `h`
gives the slice of spent coins. The view has at most `N` keys now. The result has no view if an
entry is missing. -/
def ConnectAllResult (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p v b : Word)
    (bs : List Word) (B : BtcLean.Block) (hs zs vs : List (Word × Nat)) (h : Word) (N : Nat)
    (c : List Coin) (e : Nat) (out : Option (CoinTable × List Coin)) (q : Nat → Word)
    (heap : Memory) : Prop :=
  ∃ hs' vs' t' c', BlockCoins G S V heap p bs B.txs.val hs' t' N ∧ SpentAt G S heap h zs c' e ∧
    BoxHashAt G heap b B.header.hash vs' ∧
    (∀ s ∈ hs' ++ zs, Fresh G m heap (hs ++ zs) s) ∧
    (∀ s ∈ (b + 56#64, 8) :: vs', Fresh G m heap ((b + 56#64, 8) :: vs) s) ∧
    (∀ s ∈ hs', Away s zs) ∧ (∀ s ∈ hs' ++ zs, Away s ((b + 56#64, 8) :: vs')) ∧
    match out with
    | none => q 10 ≠ 0#64
    | some (x, y) => q 10 = 0#64 ∧ q 11 = 0#64 ∧ t' = x ∧ c' = c ++ y ∧
        Symbolic.Bytes heap (v + 8#64) B.header.hash.bytes

set_option maxRecDepth 65536 in
/-- The view is at X10 and the btcutil.Block is at X11. X12 points to the slice of spent coins or
is nil. -/
theorem leads_coinConnectAll (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (code : CoinCode G.p m)
    (ready : Ready G S r m [(r 2 + 8#64, 24), (r 10 + 8#64, 32)]
      ([(r 10, 8), (r 11 + 64#64, 4)] ++ ((hs ++ zs) ++ ((r 11 + 56#64, 8) :: vs))) (G.deep + 832)
      (connectAllCost G V B.txs.val n + 2 * G.fee))
    (able : ∀ s ∈ (hs ++ zs) ++ ((r 11 + 56#64, 8) :: vs), Able G S s)
    (apart : ∀ s ∈ (hs ++ zs) ++ ((r 11 + 56#64, 8) :: vs), Away s [(r 10, 8), (r 11 + 64#64, 4)])
    (far : ∀ s ∈ hs, Away s zs) (off : ∀ s ∈ hs ++ zs, Away s ((r 11 + 56#64, 8) :: vs))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (view : Shown G.p.readable 8 (r 10, 8))
    (best : Owned G.p.readable G.p.writable 8 (r 10 + 8#64, 32)) (map : readLE m (r 10) 8 = p)
    (block : BlockBoxAt G S (r 11) B) (at_ : readLE m (r 11 + 64#64) 4 = BitVec.ofNat 64 height)
    (low : height < 2 ^ 31) (coins : BlockCoins G S V m p bs B.txs.val hs t n)
    (at_bs : ∀ i < B.txs.val.length,
      bs[i]? = some (S.data (S.data (r 11 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (spent : SpentAt G S m (r 12) zs c ((B.txs.val.flatMap spentBy).length + e))
    (cache : BoxHashAt G m (r 11) B.header.hash vs) (small : ∀ tx ∈ B.txs.val, Bounded tx)
    (few : B.txs.val.length < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64CoinConnectAllBase, r, m⟩
      (Returned G ⟨btcdRV64CoinConnectAllBase, r, m⟩
        ([(r 2 + 8#64, 24), (r 10 + 8#64, 32)] ++ ((hs ++ zs) ++ ((r 11 + 56#64, 8) :: vs)))
        (connectAllCost G V B.txs.val n + 2 * G.fee)
        (ConnectAllResult G S V m p (r 10) (r 11) bs B hs zs vs (r 12)
          (n + outCount B.txs.val) c e (t.connectTxs? height B.txs.val))) := by
  have pool := ready.pool able apart (n := 64) (by omega) rfl
  have ready' := ready.known
  have fresh : ∀ s ∈ (hs ++ zs) ++ ((r 11 + 56#64, 8) :: vs),
    Fresh G m m ((hs ++ zs) ++ ((r 11 + 56#64, 8) :: vs)) s := pool.fresh m
  have shown := block.shown
  have rows := block.txs
  clear ready able apart
  obtain ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ := code
  go_start 64
  replace now := now.widen (hs := (hs ++ zs) ++ ((r 11 + 56#64, 8) :: vs))
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  go_run
  go_keep pool leads_blockTransactions (b := B) with q heap ⟨list, count, -⟩
  have kept : ConnectKept r height B.txs.val.length p (Btcd.RiscV.storeLE 8 heap
      (r 2 + 18446744073709551600#64) (BitVec.ofNat 64 B.txs.val.length)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
  go_run 0x46
  have stores : Changes [(r 2 + 18446744073709551552#64, 64)] heap (Btcd.RiscV.storeLE 8 heap
      (r 2 + 18446744073709551600#64) (BitVec.ofNat 64 B.txs.val.length)) := by region
  replace now := now.stores (stores.mono (by simp))
  have same := pool.same (by region) stores
  replace same := fun s mem => same_trans (bytes s mem) (same s mem)
  replace pool := pool.stores now.able (stores.mono (by simp))
  refine leads_connectEach (u := r) (k := 2 * G.fee) (height := height) (e := e) (hs₀ := hs)
    (ks := (r 11 + 56#64, 8) :: vs) lib gl rows at_bs small few low link thread (by omega) frame
    args view shown ?away B.txs.val.length 0 _ _ hs _ t c n (Nat.zero_add _) ⟨⟨jumps, reads, sigs,
      scripts, merkle, sizes, sanity, code⟩, now.cheaper (by
        rw [List.drop_zero]; omega), pool.split.1, pool.split.2, off, far,
      coins.same lib.maps fun s mem => same s (List.mem_append_left _ (List.mem_append_left _ mem)),
      spent.same fun s mem => same s (List.mem_append_left _ (List.mem_append_right _ mem)),
      pool.split.1.fresh _, fun s mem => same s (List.mem_append_right _ mem)⟩ kept
      ?_ ?_ ?_ ?_ ?_ ?done ?lost
  case away =>
    refine ⟨?_, ?_, ?_, trivial⟩ <;> simp only [List.cons_append, List.nil_append] <;> region
  case lost =>
    intro q last hs' new' t' c' N le none some state
    obtain ⟨-, now, pool, other, off, far, coins, spent, fresh, same⟩ := state
    refine ⟨hs', vs, t', c', coins.grow lib.maps le, spent, cache.same same, fresh,
      other.fresh _, far, off, ?_⟩
    rw [List.drop_zero] at none
    rwa [none]
  case done =>
    intro q last hs' new' t' c' N le some state kept top thread'
    subst le
    obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, now, pool, other, off, far,
      coins, spent, fresh, same⟩ := state
    delta connectAllWrites connectAllHolds at *
    obtain ⟨back, -, saved, saved', -, -, -⟩ := kept
    replace cache := cache.same same
    go_run
    refine leads_callBoxHash lib.rt lib.hashes gl.types now other pool
      (fun s one t two => (off t two s one).symm) jumps code block cache ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?tail
    case tail =>
      clear pool
      go_next q mid ⟨pool, bytes, ⟨more, cache, ⟨other, off, fresh'⟩, mem⟩, shown, value⟩
      have clear := other.away _ (.tail _ mem)
      go_run 0x7e
      go_copy heap
      have key : Symbolic.Bytes heap (r 10 + 8#64) B.header.hash.bytes := fun i lt =>
        (copy i (by simpa using lt)).trans (value i lt)
      have stores : Changes [(r 10 + 8#64, 32)] mid heap := by region
      have kept := other.same (by region) stores
      have kept' := pool.same (by region) stores
      obtain ⟨now, pools⟩ := now.commit (pool.join other) (stores.mono (by simp))
      go_run
      go_return
      refine ⟨hs', vs ++ more, t', c ++ c', coins.same lib.maps fun s mem => same_trans
        (bytes s (List.mem_append_left _ mem)) (kept' s (List.mem_append_left _ mem)),
        spent.same fun s mem => same_trans (bytes s (List.mem_append_right _ mem))
          (kept' s (List.mem_append_right _ mem)), cache.same kept, fun s mem =>
          (fresh s mem).last (pools.split.1.held s mem), fun s mem =>
          (fresh' s mem).last (pools.split.2.held s mem), far,
          fun s one t two => (off t two s one).symm, ?_⟩
      rw [List.drop_zero] at some
      rw [some]
      exact ⟨by simp only [↓readPut], by simp only [↓readPut], rfl, rfl, key⟩
    all_goals go_side
  all_goals simp only [↓readPut]
  · exact thread.symm
  · rw [Nat.mul_zero, BitVec.add_zero]

end BtcLean.Impl.ISA.RV64.Chain
