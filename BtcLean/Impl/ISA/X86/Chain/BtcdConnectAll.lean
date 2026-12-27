import BtcLean.Impl.ISA.X86.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.X86.Chain.BtcdConnectEach

/-!
  # Connecting the transactions of a block to a coin view of btcd on x86-64

  Checked claims:
  * `leads_coinConnectAll`: `(*UtxoViewpoint).connectTransactions` connects the transactions one
    after the other and stores the hash of the block, or it returns an error because an entry is
    missing.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able BlockCoins CoinMapView Fresh Given SpentAt copy_halves
  same_trans)
open BtcLean.Impl.ISA.RV64.Chain (Bounded BoxHashAt outCount)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {n height e : Nat} {p : Word} {hs zs vs : List (Word × Nat)} {bs : List Word} {B : BtcLean.Block}
  {t : CoinTable} {c : List Coin}
  {g : Flags} {fs : Word}

/-- The result of connecting a block to the view at `v`. The block is at `b`, and the pointer `h`
gives the slice of spent coins. The view has at most `N` keys now. The result has no view if an
entry is missing. -/
def ConnectAllResult (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p v b : Word)
    (bs : List Word) (B : BtcLean.Block) (hs zs vs : List (Word × Nat)) (h : Word) (N : Nat)
    (c : List Coin) (e : Nat) (out : Option (CoinTable × List Coin)) (q : Nat → Word)
    (heap : Memory) : Prop :=
  ∃ hs' vs' t' c', BlockCoins G.base S V heap p bs B.txs.val hs' t' N ∧
    SpentAt G.base S heap h zs c' e ∧
    BoxHashAt G.base heap b B.header.hash vs' ∧
    (∀ s ∈ hs' ++ zs, Fresh G.base m heap (hs ++ zs) s) ∧
    (∀ s ∈ (b + 56#64, 8) :: vs', Fresh G.base m heap ((b + 56#64, 8) :: vs) s) ∧
    (∀ s ∈ hs', Away s zs) ∧ (∀ s ∈ hs' ++ zs, Away s ((b + 56#64, 8) :: vs')) ∧
    match out with
    | none => q 0 ≠ 0#64
    | some (x, y) => q 0 = 0#64 ∧ q 3 = 0#64 ∧ t' = x ∧ c' = c ++ y ∧
        Symbolic.Bytes heap (v + 8#64) B.header.hash.bytes

set_option maxRecDepth 65536 in
/-- The view is at RAX and the btcutil.Block is at RBX. RCX points to the slice of spent coins or
is nil. -/
theorem leads_coinConnectAll (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (code : CoinCode G m)
    (ready : Ready G S r m [(r 4 + 8#64, 24), (r 0 + 8#64, 32)]
      ([(r 0, 8), (r 3 + 64#64, 4)] ++ ((hs ++ zs) ++ ((r 3 + 56#64, 8) :: vs))) (G.deep + 888)
      (connectAllCost G V B.txs.val n + 2 * G.fee))
    (able : ∀ s ∈ (hs ++ zs) ++ ((r 3 + 56#64, 8) :: vs), Able G.base S s)
    (apart : ∀ s ∈ (hs ++ zs) ++ ((r 3 + 56#64, 8) :: vs),
      Away s [(r 4, 8), (r 0, 8), (r 3 + 64#64, 4)])
    (far : ∀ s ∈ hs, Away s zs) (off : ∀ s ∈ hs ++ zs, Away s ((r 3 + 56#64, 8) :: vs))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (view : Shown (reads G.p) 8 (r 0, 8))
    (best : Owned (reads G.p) (writes G.p) 8 (r 0 + 8#64, 32)) (map : readLE m (r 0) 8 = p)
    (block : BlockBoxAt G S (r 3) B) (at_ : readLE m (r 3 + 64#64) 4 = BitVec.ofNat 64 height)
    (low : height < 2 ^ 31) (coins : BlockCoins G.base S V m p bs B.txs.val hs t n)
    (at_bs : ∀ i < B.txs.val.length,
      bs[i]? = some (S.data (S.data (r 3 + 72#64) + BitVec.ofNat 64 (8 * i))))
    (spent : SpentAt G.base S m (r 1) zs c ((B.txs.val.flatMap spentBy).length + e))
    (cache : BoxHashAt G.base m (r 3) B.header.hash vs) (small : ∀ tx ∈ B.txs.val, Bounded tx)
    (few : B.txs.val.length < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64CoinConnectAllBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64CoinConnectAllBase, r, g, m, fs⟩
        ([(r 4 + 8#64, 24), (r 0 + 8#64, 32)] ++ ((hs ++ zs) ++ ((r 3 + 56#64, 8) :: vs)))
        (connectAllCost G V B.txs.val n + 2 * G.fee)
        (ConnectAllResult G S V m p (r 0) (r 3) bs B hs zs vs (r 1)
          (n + outCount B.txs.val) c e (t.connectTxs? height B.txs.val))) := by
  have pool := ready.pool able apart (n := 72) (by omega) rfl
  have ready' := ready.known
  have shown : Shown (reads G.p) 8 _ := block.shown
  have rows := block.txs
  clear ready able apart
  obtain ⟨sigs, scripts, merkle, sizes, code⟩ := code
  xgo_start 64
  replace now := now.widen (hs := (hs ++ zs) ++ ((r 3 + 56#64, 8) :: vs))
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run
  xgo_keep pool leads_blockTransactions (b := B) with q heap ⟨list, count, -⟩
  xgo_run 73
  refine leads_name (fun last => Changes [(r 4 + 18446744073709551544#64, 72)] heap last ∧
    readLE last (r 4) 8 = readLE m (r 4) 8 ∧
    readLE last (r 4 + 18446744073709551608#64) 8 = r 5 ∧ CoinCode G last ∧
    ConnectKept r height B.txs.val.length (S.data (r 3 + 72#64)) p last)
    ⟨by region, ?_, ?_, ⟨sigs, scripts, merkle, sizes, code⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    ?onward
  case onward =>
    clear sigs scripts merkle sizes code
    intro last ⟨stores, back, base, code, kept⟩
    replace now := now.stores (stores.mono (by simp))
    have same := pool.same (by region) stores
    replace same := fun s mem => same_trans (bytes s mem) (same s mem)
    replace pool := pool.stores now.able (stores.mono (by simp))
    refine leads_connectEach (u := r) (k := 2 * G.fee) (height := height) (e := e) (hs₀ := hs)
      (ks := (r 3 + 56#64, 8) :: vs) (D := 888) lib gl rows at_bs small few low ready' (by omega)
      (by omega) args view shown B.txs.val.length 0 _ _ _ hs _ t c n (Nat.zero_add _) ⟨code,
        now.cheaper (by rw [List.drop_zero]; omega), pool.split.1, pool.split.2, off, far,
        coins.same lib.maps fun s mem =>
          same s (List.mem_append_left _ (List.mem_append_left _ mem)),
        spent.same fun s mem => same s (List.mem_append_left _ (List.mem_append_right _ mem)),
        pool.split.1.fresh _, fun s mem => same s (List.mem_append_right _ mem)⟩ (by xgo_midway)
        kept ?_ ?_ ?_ ?done ?lost
    case lost =>
      intro q last hs' new' t' c' N le none some state
      obtain ⟨-, now, pool, other, off, far, coins, spent, fresh, same⟩ := state
      refine ⟨hs', vs, t', c', coins.grow lib.maps le, spent, cache.same same, fresh,
        other.fresh _, far, off, ?_⟩
      rw [List.drop_zero] at none
      rwa [none]
    case done =>
      clear kept same bytes back base stores
      intro q g last hs' new' t' c' N le some state mid kept
      subst le
      obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, now, pool, other, off, far,
        coins, spent, fresh, same⟩ := state
      delta connectAllWrites connectAllHolds at *
      obtain ⟨-, -, saved, saved', -, -, -⟩ := kept
      replace cache := cache.same same
      clear same
      have ready₀ := ready'
      xgo_resume 64
      xgo_run
      refine leads_callBoxHash lib.rt lib.hashes gl.types now other pool
        (fun s one t two => (off t two s one).symm) code block cache ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?tail
      case tail =>
        clear pool
        xgo_next q mid ⟨pool, bytes, ⟨more, cache, ⟨other, off, fresh'⟩, mem⟩, shown, value⟩
        have clear := other.away _ (.tail _ mem)
        xgo_run 162
        refine leads_name (fun heap => Changes [(r 0 + 8#64, 32)] mid heap ∧
          Symbolic.Bytes heap (r 0 + 8#64) B.header.hash.bytes ∧
          Linked G.p BtcdCoinsAMD64.image heap) ⟨by region, ?_, code⟩ ?_
        · refine value.copy (n := 32) (Hash256.length_val _).le ?_
          copy_halves 8
        clear code
        intro heap ⟨stores, key, code⟩
        have kept := other.same (by region) stores
        have kept' := pool.same (by region) stores
        have back' : readLE heap (r 4) 8 = readLE m (r 4) 8 := by simp only [readMemory]
        have saved' : readLE heap (r 4 + 18446744073709551608#64) 8 = r 5 := by
          simp only [readMemory]
        obtain ⟨now, pools⟩ := now.commit (pool.join other) (stores.mono (by simp))
        xgo_run
        xgo_return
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
      all_goals xgo_side
    all_goals simp only [↓readPut]
  all_goals simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
