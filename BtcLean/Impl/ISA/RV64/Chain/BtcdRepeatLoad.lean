import BtcLean.Impl.ISA.RV64.Chain.BtcdFetchCoins
import BtcLean.Impl.ISA.RV64.Chain.BtcdRepeatEach
import BtcLean.Impl.ISA.RV64.Chain.BtcdRepeatScan

/-!
  # Loading the coins that a block could overwrite in btcd on RV64

  Checked claims:
  * `leads_repeatLoad`: `checkBIP0030` loads the coins for the outpoints and looks for one that is
    not spent.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {C : CacheView} {u : Nat → Word}
  {n n' depth k cost room : Nat} {p a c d : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ cs ws new : List (Word × Nat)} {t : CoinTable} {os : List OutPoint} {m heap : Memory}
  {U : OutPoint → Option Coin} {q : Nat → Word}

set_option maxRecDepth 65536 in
/-- The function has collected the outpoints `os` in the array at `d`. -/
theorem leads_repeatLoad (lib : CoinRuntime G V) (cache : CacheLibrary G C) (gl : CoinInputs G S)
    (deep : G.deep + 160 ≤ depth) (deep' : C.deep + 240 ≤ depth)
    (cheap : fetchCoinsCost G V C t os n n' + 4 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551296#64, 320))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 32))
    (view : Shown G.p.readable 8 (u 13, 8)) (shown : Shown G.p.readable 8 (u 10 + 184#64, 8))
    (away : Separate (repeatWrites (u 2)) [(u 13, 8), (u 10 + 184#64, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (holds : C.holds S m c cs U n') (few : os.length < 2 ^ 24) (some_ : os ≠ [])
    (state : RepeatState G S V ⟨u 2, ws, cost, m⟩ (u 2) (u 13) (u 10) depth new k p bs txs hs₀ hs cs
      [(d, 36 * room)] n t m heap)
    (kept : RepeatKept u txs.length p c heap) (array : NeedAt G ⟨u 2, ws, cost, m⟩ d room os heap)
    (len : readLE heap (u 2 + 18446744073709551496#64) 8 = BitVec.ofNat 64 os.length)
    (data : readLE heap (u 2 + 18446744073709551544#64) 8 = d)
    (head : RepeatHead G (u 2) a d txs.length os.length room txs.length q) :
    Leads G.p G.lib ⟨0x2f5e88#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectNoRepeatsBase, u, m⟩ ws cost fun q last =>
        Verdict (∀ o ∈ os, t.shown U o = none) (q 10) ∧
          LoadListResult G S V C m p c bs txs hs₀ cs n n' U (t, t.missing os) last) := by
  obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool, others,
    other, far, off, coins, same, fresh⟩ := state
  have last : ∀ s ∈ [(d, 36 * room)], Lasting G heap s := fun s mem =>
    List.mem_singleton.mp mem ▸ array.made.lasting now.first fun _ mem => nomatch mem
  have grow : Extends S (S.keep heap [(d, 36 * room)]) := extends_keep now.world.still
  have first : ∀ s ∈ hs ++ cs, Fresh G m heap (hs₀ ++ cs) s := fun s mem =>
    (List.mem_append.mp mem).elim
      (fun mem => (fresh s mem).more fun _ => List.mem_append_left _)
      fun mem => (others.fresh m s mem).more fun _ => List.mem_append_right _
  have living := now.live
  have made := array.made
  dsimp only at living made
  obtain ⟨now, pools, start, back⟩ := now.own_run_more (pc := btcdRV64ConnectNoRepeatsBase)
    (pool.join others) last (w' := repeatWrites (u 2)) (l' := repeatHolds (u 2) (u 13) (u 10))
    (by region) (by region) (by region) (fun s mem t one => List.mem_singleton.mp one ▸
      (other.away _ (.head _) s (List.mem_append_left [(u 13, 8), (u 10 + 184#64, 8)] mem)).symm)
    fun s mem t one => (List.mem_append.mp mem).elim
      (fun mem => far s mem t (List.mem_append_right _ one)) fun mem => off s mem t one
  refine Leads.mono (?_ : Leads G.p G.lib _ (Returned G ⟨btcdRV64ConnectNoRepeatsBase, u, heap⟩
    (repeatWrites (u 2) ++ (hs ++ cs)) k _)) fun t => back _ t
  replace coins := grow.blockCoins coins
  replace holds := cache.extend (cache.same holds same) grow
  replace gl := grow.coinInputs gl
  have list := array.input (S := S) (few.trans (by decide))
  have away' := away
  obtain ⟨saved', chain, saved, -, map, cached⟩ := kept
  obtain ⟨top, thread, at5, at6, at7, at8, at10, at11⟩ := head
  clear other last
  have within : Within (S.keep heap [(d, 36 * room)]).I (d, 36 * room) := keep_within (.head _)
  generalize named : S.keep heap [(d, 36 * room)] = S' at *
  delta repeatWrites repeatHolds at *
  obtain ⟨clear, clear', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear'
  have still := now.world.still
  have skirts := now.skirts
  go_run
  refine leads_renew now pools .nil (fun _ _ => away_nil) (leads_fetchCoins (S := S') (hs := hs)
    (cs := cs) (n := n) (n' := n') (t := t) (p := p) (bs := bs) (txs := txs) (U := U) (os := os)
    (depth := depth - 160) lib cache gl
    ⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩ (by omega) (by omega)
    ?_ pools.able ?_ (fun s mem t one => far s mem t (List.mem_append_left _ one)) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ few some_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?next
  case next =>
    go_next v last ⟨renew, -, -, zero, zero', result⟩
    go_run 0x1da
    obtain ⟨N, hs', cs', es, eq, coins, holds, fresh₂, fresh₃, farC, farN⟩ := result
    obtain ⟨poolH, -, -⟩ := renew _ fresh₂
    obtain ⟨poolN, -, -⟩ := renew N fun s mem => (fresh₃ s mem).more fun _ mem => nomatch mem
    have lasting := fun s mem => (fresh₃ s mem).lasting now.first fun _ mem => nomatch mem
    have grow₂ : Extends S' (S'.keep last N) := extends_keep now.world.still
    obtain ⟨now, pools, start', back'⟩ := now.own_run_more (pc := btcdRV64ConnectNoRepeatsBase)
      (r := u) poolH lasting (w' := repeatWrites (u 2)) (l' := repeatHolds (u 2) (u 13) (u 10))
      (by region) (by region) (by region) (fun s mem t one => (poolN.away t one s
        (List.mem_append_left [(u 13, 8), (u 10 + 184#64, 8)] mem)).symm) farN
    refine Leads.mono (?_ : Leads G.p G.lib _ (Returned G ⟨btcdRV64ConnectNoRepeatsBase, u, last⟩
      (repeatWrites (u 2) ++ (hs' ++ cs')) _ _)) fun t => back' _ t
    have kept : ScanKept u os.length p last := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
    refine Leads.mono (leads_repeatScan (start := last) (S := S'.keep last N) lib
      (grow₂.coinInputs gl).types (grow₂.outPoints list) (by omega) (by omega) frame args view away'
      link thread' coins os.length 0 _ last (Nat.zero_add _)
      ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ now pools
      (fun _ _ _ _ => rfl) kept ?_ ?_ ?_ ?_ (fun _ mem => nomatch mem)) fun state back => ?_
    case refine_5 =>
      refine back.imp fun q last' ⟨verdict, same, now', pool'⟩ => ?_
      have keep : S'.keep last' N = S.keep last' ((d, 36 * room) :: N) := by
        rw [← named]
        exact keep_keep
      have later : Extends (S'.keep last N) (S'.keep last' N) :=
        ⟨fun _ => id, now'.world.still⟩
      have held := fun s (own : Within (S'.keep last N).I s) =>
        (now'.world.lasting own).held now'.stack.high
      refine ⟨?_, (d, 36 * room) :: N, hs',
        cs', es, eq, ?_, ?_, fun s mem => ?_, fun s mem => ?_, farC, fun s mem t one => ?_⟩
      · have same_ : (∀ o ∈ os, (t.load ((t.missing os).zip es)).gone o) ↔
            ∀ o ∈ os, t.shown U o = none :=
          forall_congr' fun o => imp_congr_right fun mem => CoinTable.gone_load eq mem
        exact (propext same_) ▸ verdict
      · rw [← keep]
        exact later.blockCoins (coins.same lib.maps fun s mem =>
          same s (List.mem_append_left _ mem))
      · rw [← keep]
        exact cache.extend (cache.same holds fun s mem =>
          same s (List.mem_append_right _ mem)) later
      · exact ((fresh₂ s mem).chain first living).last (pool'.held s mem)
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact made.last (held _ fun x hit => .inl (within x hit))
        · exact ((fresh₃ s mem).chain (fun _ mem => nomatch mem) living).last
            (held _ (keep_within mem))
      · rcases List.mem_cons.mp one with rfl | one
        · exact fun x hit other => (poolH.able s mem x hit).2.2 (within x other)
        · exact farN s mem t one
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut, Nat.mul_zero, BitVec.add_zero]
    · simp only [↓readPut]
  case refine_1 =>
    refine now.ready_pool pools ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try go_side
  case refine_2 => exact (pools.less (qs := [(u 13, 8)]) (by region)).away
  all_goals (try go_side)

end BtcLean.Impl.ISA.RV64.Chain
