import BtcLean.Impl.ISA.BlockImages.BtcdBestRV64
import BtcLean.Impl.ISA.RV64.Chain.BestCoins

/-!
  # Calls of connectBestChain that connect a block

  Checked claims:
  * `BestRun.slice`: `makeslice` returns new storage for the coins that a block spends.
  * `BestRun.store`: `connectTransactions` changes the coins of the cache.
  * `BestRun.connect`: `connectBlock` appends the block to the best chain.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {S : Given} {A : Activation} {old : List (Word × Nat)}
  {u q : Nat → Word} {i v t : Word} {s : BestStore} {l : List BlockHeader}
  {W : Word → Word} {depth e : Nat} {m : Memory} {post : State → Prop} {C : CoinView}
  {c : CoinState} {B : BtcLean.Block}

/-- A call that leaves the ranges `ks` alone is a call that could change them. -/
private theorem leads_beside {pc : Word} {k : Nat} {rs ks : List (Word × Nat)}
    {out : (Nat → Word) → Memory → Prop}
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ rs k out))
    (held : ∀ r ∈ ks, Held G (q 2) m r) (away : ∀ r ∈ ks, Away r rs) :
    Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ (rs ++ ks) k fun q heap => out q heap ∧
      (∀ r ∈ ks, Same r m heap) ∧ ∀ r ∈ ks, ∀ x, Hits r x → G.heap.live heap x) :=
  call.mono fun _ back => ⟨back.at_, back.top, back.thread, back.live, back.room, back.tidy,
    fun x safe off => back.kept x safe (outside_iff.mpr fun r mem =>
      outside_iff.mp off r (List.mem_append_left _ mem)),
    back.out, fun r mem x hit => back.kept x (held r mem x hit) (outside_iff.mpr
      fun r' one other => away r mem r' one x hit other),
    fun r mem x hit => back.live x (held r mem x hit).live⟩

/-- `makeslice` returns room for `n` coins. The room belongs to the coins now. -/
theorem BestRun.slice {n : Nat} (run : BestRun G V C S A old u i v s t l W c depth e q m)
    (rt : Runtime G) (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10))
    (type : Constant S btcdRV64SpentOutputTypeBase btcdRV64SpentOutputType)
    (deep : G.deep + 512 ≤ depth) (a₀ : q 10 = 0x531f80#64) (a₁ : q 11 = 0#64)
    (a₂ : q 12 = BitVec.ofNat 64 n) (small : 40 * n ≤ 2 ^ 32) (link : (q 1).toNat % 2 = 0)
    (cheap : G.fee + 2 * (40 * n) ≤ e)
    (next : BestTurns G V C S A old u i v t l W depth (e - (G.fee + 2 * (40 * n))) m (q 1)
      (fun s' c' q' _ => c' = c ∧ s' = { s with coins := (q' 10, 40 * n) :: s.coins } ∧
        Owned G.p.readable G.p.writable 8 (q' 10, 40 * n)) post) :
    Leads G.p G.lib ⟨0x7e078#64, q, m⟩ post := by
  have top := run.top
  have frame := run.rest.frame
  have pool := run.pool.sub fun _ => BestStore.coins_sub
  have size : readLE S.start 0x531f80#64 8 = 40#64 := type.read 0 8 40 (by decide)
  have sub : Covered [(q 2 + 8#64, 24)] (bestLocals u) := by rw [top]; region
  have call := rt.makeSlice S q m 40 0 n 8 (run.now.ready (rs := [(q 2 + 8#64, 24)]) (qs := [])
    .refl link top run.thread (by rw [top]; region) (by rw [top]; region)
    (fun _ mem => nomatch mem) (by omega) cheap (by rw [top]; go_separate))
    (by rw [a₀]; exact type.own) (by rw [a₀]; exact size) a₁ a₂ (by decide) (Nat.zero_le _)
    (by omega) small rfl rfl
  have away := (pool.less (qs := [(q 2 + 8#64, 24)]) (by rw [top]; region)).away
  refine run.toBestState.renew lib (leads_beside call (by rw [top]; exact pool.held) away)
    sub cheap fun q' heap ⟨⟨fresh, own, _⟩, bytes, live⟩ state spares frozen => ?_
  rw [top] at spares
  have new : ∀ r ∈ (q' 10, 40 * n) :: s.coins, Fresh G m heap s.coins r :=
    List.forall_mem_cons.mpr ⟨fresh.more (List.nil_subset _), fun r mem x hit =>
      ⟨(pool.able r mem x hit).1, (pool.able r mem x hit).2.1, live r mem x hit, fun _ =>
        ⟨r, mem, hit⟩⟩⟩
  exact next _ c q' heap ⟨rfl, rfl, own⟩ ⟨state _ new, coins.more (coins.same run.coins bytes)
    fun r mem => .tail _ mem⟩ (by region) frozen

/-- The slice with the coins that the block has spent is a local variable. -/
abbrev bestSpent (u : Nat → Word) : Word := u 2 + 18446744073709551496#64

/-- `connectTransactions` changes the coins of the cache, or it misses a coin. -/
theorem BestRun.store {d : Word} (run : BestRun G V C S A old u i v s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10)) (code : Linked G.p C.code m)
    (deep : C.deep ≤ depth) (cache : Within S.I (u 10 + 184#64, 8))
    (a₀ : q 10 = S.data (u 10 + 184#64)) (a₂ : q 12 = bestSpent u) (settled : c.ahead = none)
    (block : c.blocks (q 11) B (c.chain.length + 1)) (tall : c.chain.length + 1 < 2 ^ 31)
    (passes : BlockPasses C.pow C.params (C.after c.chain) B)
    (data : readLE m (bestSpent u) 8 = d) (len : readLE m (bestSpent u + 8#64) 8 = 0#64)
    (cap : readLE m (bestSpent u + 16#64) 8 = BitVec.ofNat 64 (spendCount B))
    (room : (d, 40 * spendCount B) ∈ s.coins)
    (own : Owned G.p.readable G.p.writable 8 (d, 40 * spendCount B))
    (link : (q 1).toNat % 2 = 0) (cheap : C.cost (c.count + B.size) ≤ e)
    (missing : ∀ q' heap, ¬C.exist (C.after c.chain) B → q' 10 ≠ 0#64 → q' 10 ≠ ruleErrorTable →
      BestState G V S A old u i v { s with coins := [] } t l W depth
        (e - C.cost (c.count + B.size)) q' heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post)
    (next : ∀ s' c' q' heap, (C.exist (C.after c.chain) B ∧ q' 10 = 0#64 ∧ ∃ cs k,
        k ≤ c.count + B.size ∧ s' = { s with coins := cs } ∧ c' = { c with
          ahead := some B
          view := none
          inputs := none
          count := k
          spent := fun x B' => c.spent x B' ∨
            x = (readLE heap (bestSpent u) 8, readLE heap (bestSpent u + 8#64) 8) ∧ B' = B }) →
      BestRun G V C S A old u i v s' t l W c' depth (e - C.cost (c.count + B.size)) q' heap →
      Same (bestFlag u, 8) m heap → Frozen G.p m heap → Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨0x2f0a58#64, q, m⟩ post := by
  have top := run.top
  have frame := run.rest.frame
  have pool := run.pool.sub fun _ => BestStore.coins_sub
  delta bestSpent at *
  have sub : Covered [(q 2 + 8#64, 24), (q 12, 24)] (bestLocals u) := by rw [top, a₂]; region
  have place : Owned G.p.readable G.p.writable 8 (q 12, 24) := by rw [a₂]; region
  subst data
  refine run.toBestState.renew lib (rs := [(q 2 + 8#64, 24), (q 12, 24)]) (coins.store S q m
    s.coins c B (spendCount B) (run.now.ready_pool (qs := []) pool .refl link top run.thread
      (by rw [top, a₂]; region) (by rw [top, a₂]; region) (fun _ mem => nomatch mem) deep cheap
      (by rw [top, a₂]; go_separate)) pool.able (by rw [top]; region) cache a₀ run.coins settled
    block tall passes place (by rw [a₂]; exact len) (by rw [a₂]; exact cap) (by rw [a₂]; exact room)
    (by rw [a₂]; exact own) rfl code) sub cheap fun q' heap ⟨yes, no⟩ state spares frozen => ?_
  rw [top, a₂] at spares
  by_cases ok : C.exist (C.after c.chain) B
  · obtain ⟨nil, cs, k, le, fresh, held⟩ := yes ok
    rw [a₂] at held
    exact next _ _ q' heap ⟨ok, nil, cs, k, le, rfl, rfl⟩ ⟨state cs fresh, held⟩
      (by delta bestFlag; region) frozen
  · obtain ⟨some, other⟩ := no ok
    exact missing q' heap ok some other (state [] fun _ mem => nomatch mem) frozen

/-- `connectBlock` appends the block to the best chain. -/
theorem BestRun.connect {x : Word} (run : BestRun G V C S A old u i v s t l W c depth e q m)
    (coins : CoinLibrary G V C (u 10)) (code : Linked G.p C.code m)
    (deep : C.deep ≤ depth) (a₀ : q 10 = u 10) (node : q 11 = x)
    (tip : l = (C.after c.chain).headers) (chain : ChainAt G S x (B.header :: l))
    (ahead : c.ahead = some B) (block : c.blocks (q 12) B (c.chain.length + 1))
    (spent : c.spent (q 13, q 14) B)
    (passes : BlockPasses C.pow C.params (C.after c.chain) B)
    (exist : C.exist (C.after c.chain) B) (link : (q 1).toNat % 2 = 0)
    (cheap : C.cost (c.count + B.size) ≤ e)
    (next : ∀ s' c' q' heap, (q' 10 = 0#64 ∧ ∃ p k hs cs n, n ≤ c.count + B.size ∧
        s' = ⟨p, k, s.status, ∅, hs, cs⟩ ∧ c' = { c with
          chain := B :: c.chain
          ahead := none
          view := none
          inputs := none
          count := n }) →
      BestRun G V C S A old u i v s' x (B.header :: l) W c' depth
        (e - C.cost (c.count + B.size)) q' heap →
      Same (u 2 + 18446744073709551384#64, 232) m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨0x2dcaf8#64, q, m⟩ post := by
  subst node
  obtain ⟨⟨now, pool, fresh, rest, top, thread, ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩, index⟩, held⟩ := run
  obtain ⟨link', thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := id rest
  have object := site.object
  delta bestRanges at now pool away
  have lock := index.lock
  have front {r : Word × Nat} (mem : r ∈ (s.array, 8 * s.room) :: (s.marks ++ s.coins)) :
      r ∈ s.ranges := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact .tail _ (List.mem_append_right _ mem)
  have back {r : Word × Nat} (mem : r ∈ s.status) : r ∈ s.ranges :=
    .tail _ (List.mem_append_left _ mem)
  have mine := pool.sub (ks := (s.array, 8 * s.room) :: (s.marks ++ s.coins)) fun _ => front
  have bytes := pool.sub (ks := s.status) fun _ => back
  have far : ∀ r ∈ (s.array, 8 * s.room) :: (s.marks ++ s.coins), Away r s.status :=
    fun r mem r' one => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact index.apart r' (List.mem_append_left _ one)
      · exact (index.apart₁ r' one r mem).symm
  have sub : Covered [(q 2 + 8#64, 48), (i + 24#64, 24), (i + 56#64, 8), (v, 32)]
      ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v) := by rw [top]; region
  have both := bytes.join mine
  have call := coins.connect S q m i v s.array t (readLE m (i + 56#64) 8) s.room l s.status
    s.marks s.coins s.dirty c B (now.ready_pool (qs := []) both .refl link top thread sub sub
      (fun _ mem => nomatch mem) deep cheap (by rw [top]; go_separate)) far
    (fun r mem => index.off r (back mem)) mine.able
    (fun r mem => index.apart r (List.mem_append_right _ mem)) index.apart₂
    (by rw [top]; region) a₀ site lock rfl index.marks index.dirty index.free index.view
    index.array tip chain held ahead block spent passes exist code
  refine leads_renew now mine bytes far call .refl top thread sub sub
    (fun r mem => ⟨r, mem, .refl⟩) cheap
    fun q' heap top' thread' _ now still spares ⟨renew, others, same, result⟩ frozen => ?_
  rw [top] at spares
  obtain ⟨nil, lock, free, p, k, hs, cs, n, le, new, apart, apart₂, marks, view, own, holds⟩ :=
    result
  obtain ⟨own', far', new⟩ := renew _ new
  refine next _ _ q' heap ⟨nil, p, k, hs, cs, n, le, rfl, rfl⟩ ⟨⟨now, ?_, ?_, rest, top', thread',
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, holds⟩ ?_ frozen
  · refine (own'.join others).sub fun r mem => List.mem_append.mpr ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl (.head _)
    · exact (List.mem_append.mp mem).elim .inr fun mem => .inl (.tail _ mem)
  · intro r mem
    have trace {r : Word × Nat} (mem : r ∈ (p, 8 * k) :: (hs ++ cs)) : Fresh G A.mem heap old r :=
      (new r mem).trace fun o one => fresh o (front one)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact trace (.head _)
    · rcases List.mem_append.mp mem with mem | mem
      · exact (fresh r (back mem)).last (others.held r mem)
      · exact trace (.tail _ mem)
  case refine_9 =>
    exact index.build rfl lock free marks rfl view (List.cons_ne_nil _ _) own same apart apart₂
      far' fun r mem => (new r mem).off now.first fun o one => index.off o (front one)
  all_goals first | region | simp only [readMemory]

end BtcLean.Impl.ISA.RV64.Chain
