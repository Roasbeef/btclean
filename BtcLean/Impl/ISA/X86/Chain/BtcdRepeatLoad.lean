import BtcLean.Impl.ISA.X86.Chain.BtcdFetchCoins
import BtcLean.Impl.ISA.X86.Chain.BtcdRepeatEach
import BtcLean.Impl.ISA.X86.Chain.BtcdRepeatScan
import BtcLean.Impl.ISA.X86.Chain.Go.OwnRun
import BtcLean.Impl.ISA.X86.Chain.Go.SetCalls

/-!
  # Loading the coins that a block could overwrite in btcd on x86-64

  Checked claims:
  * `leads_repeatLoad`: `checkBIP0030` loads the coins for the outpoints and looks for one that is
    not spent.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CacheView CoinMapView Extends Fresh Given Lasting extends_keep
  keep_keep keep_within)
open BtcLean.Impl.ISA.RV64.Chain (LoadListResult NeedAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {C : CacheView} {u : Nat → Word}
  {n n' depth k cost D room : Nat} {p a c d : Word} {bs : List Word} {txs : List Tx}
  {hs hs₀ cs ws new : List (Word × Nat)} {t : CoinTable} {os : List OutPoint}
  {start heap : Memory} {U : OutPoint → Option Coin} {q : Nat → Word} {g g₀ : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The function has collected the outpoints `os` in the array at `d`. -/
theorem leads_repeatLoad (lib : CoinRuntime G V) (cache : CacheLibrary G C) (gl : CoinInputs G S)
    (deep : G.deep + 160 ≤ depth) (deep' : C.deep + 248 ≤ depth)
    (cheap : fetchCoinsCost G V C t os n n' + 4 * G.fee ≤ k)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 7, 8), (u 0 + 184#64, 8)] D cost)
    (big : 328 ≤ D) (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 32))
    (view : Shown (reads G.p) 8 (u 7, 8)) (shown : Shown (reads G.p) 8 (u 0 + 184#64, 8))
    (holds : C.holds S start c cs U n') (few : os.length < 2 ^ 24) (some_ : os ≠ [])
    (mid : Midway G 320 u start q heap)
    (state : RepeatState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) (u 0) depth new k p bs txs hs₀
      hs cs [(d, 36 * room)] n t start heap)
    (kept : RepeatKept u p c heap) (array : NeedAt G.base ⟨u 4, ws, cost, start⟩ d room os heap)
    (len : readLE heap (u 4 + 18446744073709551480#64) 8 = BitVec.ofNat 64 os.length)
    (data : readLE heap (u 4 + 18446744073709551528#64) 8 = d)
    (at2 : q 2 = BitVec.ofNat 64 os.length) (at6 : q 6 = d)
    (at7 : q 7 = BitVec.ofNat 64 room) :
    Leads G.p G.lib ⟨0x7cbd3b#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectNoRepeatsBase, u, g₀, start, fs⟩ ws cost fun q last =>
        Verdict (∀ o ∈ os, t.shown U o = none) (q 0) ∧
          LoadListResult G.base S V C start p c bs txs hs₀ cs n n' U (t, t.missing os) last) := by
  obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, others,
    other, far, off, coins, older, fresh⟩ := state
  have last : ∀ s ∈ [(d, 36 * room)], Lasting G.base heap s := fun s mem =>
    List.mem_singleton.mp mem ▸ array.made.lasting now.first fun _ mem => nomatch mem
  have grow : Extends S (S.keep heap [(d, 36 * room)]) := extends_keep now.world.still
  have first : ∀ s ∈ hs ++ cs, Fresh G.base start heap (hs₀ ++ cs) s := fun s mem =>
    (List.mem_append.mp mem).elim
      (fun mem => (fresh s mem).more fun _ => List.mem_append_left _)
      fun mem => (others.fresh start s mem).more fun _ => List.mem_append_right _
  have living := now.live
  have made := array.made
  dsimp only at living made
  have back₀ := mid.back
  have saved := mid.saved
  simp only [subLiteral] at saved
  delta repeatWrites repeatHolds at *
  obtain ⟨own, pools, self, finish⟩ := own_run (pc := btcdAMD64ConnectNoRepeatsBase) (f := g₀)
    (fs := fs) (r := u) (w' := [(u 4 + 18446744073709551288#64, 328), (u 4 + 8#64, 32)])
    (l' := [(u 4 + 18446744073709551288#64, 328), (u 4 + 8#64, 32), (u 4, 8), (u 7, 8),
      (u 0 + 184#64, 8)]) now (pool.join others) last (by region) (by region) (by region)
    (fun s mem t one => List.mem_singleton.mp one ▸
      (other.away _ (.head _) s
        (List.mem_append_left [(u 4, 8), (u 7, 8), (u 0 + 184#64, 8)] mem)).symm)
    (fun s mem t one => (List.mem_append.mp mem).elim
      (fun mem => far s mem t (List.mem_append_right _ one)) fun mem => off s mem t one) back₀
  refine Leads.mono ?_ fun t back => finish _ t back
  have ready₂ := ready.again now (N := [(d, 36 * room)]) back₀ last fun s mem t one =>
    by
      rw [List.mem_singleton.mp one]
      refine (other.away _ (.head _) s ?_).symm
      rw [List.mem_singleton.mp mem]
      exact List.Mem.tail _ (List.Mem.head _)
  replace now := own
  replace coins := grow.blockCoins coins
  replace holds := cache.extend (cache.same holds older) grow
  replace gl := coinInputs_more grow gl
  have list := array.input (S := S) (few.trans (by decide))
  obtain ⟨chain, view', map, cached⟩ := kept
  clear other last own
  have within : Within (S.keep heap [(d, 36 * room)]).I (d, 36 * room) := keep_within (.head _)
  generalize named : S.keep heap [(d, 36 * room)] = S' at *
  have still := now.world.still
  have ready' := ready₂
  xgo_resume 320
  have apart : Apart (u 4 + 18446744073709551288#64, 328) (u 7, 8) := away (u 7, 8) (by simp)
  have apart' : Apart (u 4 + 18446744073709551288#64, 328) (u 0 + 184#64, 8) :=
    away (u 0 + 184#64, 8) (by simp)
  xgo_run
  have living' := fun mid (stores : Changes [(u 4 + 18446744073709551288#64, 328),
    (u 4 + 8#64, 32)] heap mid) => (now.stores stores).live
  refine leads_renew now pools .nil (fun _ _ => away_nil) (leads_fetchCoins (S := S') (hs := hs)
    (cs := cs) (n := n) (n' := n') (t := t) (p := p) (bs := bs) (txs := txs) (U := U) (os := os)
    (depth := depth - 160) lib cache gl ⟨sigs, scripts, merkle, sizes, code⟩ (by omega) (by omega)
    ?ready pools.able ?apart (fun s mem t one => far s mem t (List.mem_append_left _ one)) ?args
    ?view ?map ?coins ?holds ?list ?len few some_) ?_ ?_ ?_ ?_ ?_ ?_ ?next
  case next =>
    xgo_next v last ⟨renew, -, -, zero, zero', result⟩
    obtain ⟨N, hs', cs', es, eq, coins, holds, fresh₂, fresh₃, farC, farN⟩ := result
    obtain ⟨poolH, -, -⟩ := renew _ fresh₂
    obtain ⟨poolN, -, -⟩ := renew N fun s mem => (fresh₃ s mem).more fun _ mem => nomatch mem
    have made' := fun s mem =>
      (fresh₃ s mem).chain (old' := []) (fun _ mem => nomatch mem) (living' _ (by region))
    have lasting := fun s mem => (made' s mem).lasting now.first fun _ mem => nomatch mem
    have grow₂ : Extends S' (S'.keep last N) := extends_keep now.world.still
    have back₁ : readLE last (u 4) 8 = readLE heap (u 4) 8 := by simp only [readMemory]
    have view₁ : readLE last (u 4 + 32#64) 8 = u 7 := by simp only [readMemory]
    have count₁ : readLE last (u 4 + 18446744073709551480#64) 8 = BitVec.ofNat 64 os.length := by
      simp only [readMemory]
    have data₁ : readLE last (u 4 + 18446744073709551528#64) 8 = d := by
      simp only [readMemory]
    have saved₁ : readLE last (u 4 + 18446744073709551608#64) 8 = u 5 := by
      simp only [readMemory]
    have map₁ : readLE last (u 7) 8 = p := by simp only [readMemory]
    have code' : ConnectCode G last := ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩
    have ready₃ := ready'.again now (N := N) back₁ lasting fun s mem t one =>
      (poolN.away t one s (by
        rw [List.mem_singleton.mp mem]
        exact List.Mem.tail _ (List.Mem.head _))).symm
    xgo_run 566
    obtain ⟨own, pools, self, finish⟩ := own_run (pc := btcdAMD64ConnectNoRepeatsBase) (f := g₀)
      (fs := fs) (r := u) (w' := [(u 4 + 18446744073709551288#64, 328), (u 4 + 8#64, 32)])
      (l' := [(u 4 + 18446744073709551288#64, 328), (u 4 + 8#64, 32), (u 4, 8), (u 7, 8),
        (u 0 + 184#64, 8)]) now poolH lasting (by region) (by region) (by region)
      (fun s mem t one => (poolN.away t one s
        (List.mem_append_left [(u 4, 8), (u 7, 8), (u 0 + 184#64, 8)] mem)).symm) farN back₁
    refine Leads.mono ?_ fun t back => finish _ t back
    refine Leads.mono (leads_repeatScan (start := last) (S := S'.keep last N) (g₀ := g₀) lib
      (coinInputs_more grow₂ gl).types (grow₂.outPoints list) (by omega) (by omega) ready₃ big args
      view coins os.length 0 _ _ last (Nat.zero_add _) ?mid code' own pools (fun _ _ _ _ => rfl)
      ⟨view₁, count₁, map₁⟩ ?_ ?_ (fun _ mem => nomatch mem)) fun state back => ?after
    case mid => xgo_midway
    case after =>
      refine back.imp fun q last' ⟨verdict, same, now', pool'⟩ => ?_
      have keep : S'.keep last' N = S.keep last' ((d, 36 * room) :: N) := by
        rw [← named]
        exact keep_keep
      have later : Extends (S'.keep last N) (S'.keep last' N) :=
        ⟨fun _ => id, now'.world.still⟩
      have held := fun s (own : Within (S'.keep last N).I s) =>
        (now'.world.lasting own).held now'.stack.high
      have newH := (renew _ fresh₂).2.2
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
      · exact ((newH s mem).chain first living).last (pool'.held s mem)
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact made.last (held _ fun x hit => .inl (within x hit))
        · exact ((made' s mem).chain (fun _ mem => nomatch mem) living).last
            (held _ (keep_within mem))
      · rcases List.mem_cons.mp one with rfl | one
        · exact fun x hit other => (poolH.able s mem x hit).2.2 (within x other)
        · exact farN s mem t one
    all_goals simp only [↓readPut, Nat.mul_zero, BitVec.add_zero]
  case ready =>
    refine ready_pool (qs := [(u 7, 8)]) now pools ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      <;> try xgo_side
  case apart =>
    exact (pools.less (qs := [(u 4 + 18446744073709551288#64, 8), (u 7, 8)]) (by region)).away
  case view => exact view
  case list => exact list
  case coins =>
    exact coins.same lib.maps fun s mem => pools.same (w := [(u 4 + 18446744073709551288#64, 8)])
      (by region) (by region) s (List.mem_append_left _ mem)
  case holds =>
    exact cache.same holds fun s mem => pools.same (w := [(u 4 + 18446744073709551288#64, 8)])
      (by region) (by region) s (List.mem_append_right _ mem)
  case map => simp only [↓readPut, readMemory]
  all_goals try simp only [↓readPut]
  all_goals first | omega | xgo_side

end BtcLean.Impl.ISA.X86.Chain
