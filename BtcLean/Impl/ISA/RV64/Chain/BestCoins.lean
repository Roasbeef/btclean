import BtcLean.Impl.ISA.RV64.Chain.BestNext
import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun
import BtcLean.Impl.ISA.RV64.Chain.Go.Reuse

/-!
  # Calls of connectBestChain that change the coins

  Checked claims:
  * `BestState.renew`: a call that changes the coins may move them to new ranges. The best
    chain and the index stay as they are.
  * `BestRun.check`: `checkConnectBlock` checks the coins of the block.
  * `BestRun.count`: `countSpentOutputs` counts the coins that the block spends.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open Wide Go

variable {G : Program} {V : IndexView} {S : Given} {A : Activation} {old rs : List (Word × Nat)}
  {u q : Nat → Word} {i v t pc : Word} {s : BestStore} {l : List BlockHeader}
  {W : Word → Word} {depth e k : Nat} {m : Memory} {post : State → Prop} {C : CoinView}
  {c : CoinState} {B : BtcLean.Block}
  {out : (Nat → Word) → Memory → Prop}

/-- The local variables that calls may change. -/
abbrev bestLocals (u : Nat → Word) : List (Word × Nat) :=
  [(u 2 + 18446744073709551336#64, 48), (u 2 + 18446744073709551392#64, 128),
    (u 2 + 18446744073709551528#64, 88)]

/-- A call changes the coins and some local variables. -/
theorem BestState.renew (run : BestState G V S A old u i v s t l W depth e q m)
    (lib : IndexLibrary G V)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩ (rs ++ s.coins) k out))
    (sub : Covered rs (bestLocals u)) (cheap : k ≤ e)
    (next : ∀ q' heap, out q' heap →
      (∀ cs, (∀ r ∈ cs, Fresh G m heap s.coins r) →
        BestState G V S A old u i v { s with coins := cs } t l W depth (e - k) q' heap) →
      Spares [(u 2 + 18446744073709551328#64, 288)] rs m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) : Leads G.p G.lib ⟨pc, q, m⟩ post := by
  obtain ⟨now, pool, fresh, rest, top, thread, ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩, index⟩ := run
  obtain ⟨link, thread', site, off, frame, spill, away, away₁, away₂, away₃⟩ := id rest
  have wide : Covered (bestLocals u)
      ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v) := by region
  have sub' : Covered rs ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v) :=
    fun r mem => by
      obtain ⟨r', one, part⟩ := sub r mem
      obtain ⟨r'', two, part'⟩ := wide r' one
      exact ⟨r'', two, part.trans part'⟩
  refine leads_renew now (pool.sub fun _ => BestStore.coins_sub)
    (pool.sub fun _ => BestStore.others_sub) index.far call .refl top thread sub' sub'
    (fun r mem => ⟨r, mem, .refl⟩) cheap
    fun q' heap top thread _ now still spares ⟨renew, others, bytes, result⟩ frozen => ?_
  have spares' : Spares ((u 2 + 18446744073709551328#64, 288) :: bestRanges u i v)
      (bestLocals u) m heap :=
    fun r mem x hit away => spares r mem x hit (outside_iff.mpr fun r' one other => by
      obtain ⟨r'', two, part⟩ := sub r' one
      exact outside_iff.mp away r'' two (part x other))
  have free := index.free
  have lock := index.lock
  delta bestRanges at away spares'
  delta bestLocals at spares'
  refine next q' heap result (fun cs new => ?_)
    (fun r mem => spares r (List.mem_singleton.mp mem ▸ .head _)) frozen
  obtain ⟨own, far, new⟩ := renew cs new
  refine ⟨now, ?_, ?_, rest, top, thread, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine (own.join others).sub fun r mem => List.mem_append.mpr (BestStore.mem_renew.mp mem)
  · intro r mem
    rcases BestStore.mem_renew.mp mem with mem | mem
    · exact (new r mem).trace fun o one => fresh o (BestStore.coins_sub one)
    · exact (fresh r (BestStore.others_sub mem)).last (others.held r mem)
  case refine_9 =>
    have others' := index.renew (cs := []) (fun _ mem => nomatch mem) fun _ mem => nomatch mem
    refine (others'.same lib (lock.same (by region)) (by region) (by region)
      (by simp only [readMemory]) fun r mem => ?_).renew (cs := cs) far fun r mem => ?_
    · exact bytes r ((BestStore.mem_renew.mp mem).resolve_left fun mem => nomatch mem)
    · exact (new r mem).off now.first fun o one => index.off o (BestStore.coins_sub one)
  all_goals first | region | simp only [readMemory]

/-- The function goes on behind a call that may have changed the coins. -/
abbrev BestTurns (G : Program) (V : IndexView) (C : CoinView) (S : Given) (A : Activation)
    (old : List (Word × Nat)) (u : Nat → Word) (i v t : Word) (l : List BlockHeader)
    (W : Word → Word) (depth e : Nat) (m : Memory) (at_ : Word)
    (out : BestStore → CoinState → (Nat → Word) → Memory → Prop) (post : State → Prop) : Prop :=
  ∀ s c q heap, out s c q heap → BestRun G V C S A old u i v s t l W c depth e q heap →
    Same (u 2 + 18446744073709551384#64, 232) m heap → Frozen G.p m heap →
    Leads G.p G.lib ⟨at_, q, heap⟩ post

/-- `checkConnectBlock` checks the coins of a block behind the best chain. -/
theorem BestRun.check (run : BestRun G V C S A old u i v s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10)) (code : Linked G.p C.code m)
    (deep : C.deep ≤ depth) (self : q 10 = u 10)
    (chain : ChainAt G S (q 11) (B.header :: (C.after c.chain).headers)) (settled : c.ahead = none)
    (block : c.blocks (q 12) B (c.chain.length + 1)) (view : c.view = some (q 13, c.chain))
    (flag : q 14 = 0#64) (passes : BlockPasses C.pow C.params (C.after c.chain) B)
    (genesis : B.header.hash ≠ C.params.genesis.header.hash) (link : (q 1).toNat % 2 = 0)
    (cheap : C.cost (c.count + B.size) ≤ e)
    (next : BestTurns G V C S A old u i v t l W depth (e - C.cost (c.count + B.size)) m (q 1)
      (fun s' c' q' _ => Verdict (C.accepts (C.after c.chain) B) (q' 10) ∧ ∃ cs k,
        k ≤ c.count + B.size ∧ s' = { s with coins := cs } ∧
        (C.accepts (C.after c.chain) B →
          c' = { c with view := some (q 13, B :: c.chain), inputs := none, count := k }) ∧
        (¬C.accepts (C.after c.chain) B →
          c' = { c with view := none, inputs := none, count := k })) post) :
    Leads G.p G.lib ⟨0x2f6538#64, q, m⟩ post := by
  have top := run.top
  have frame := run.rest.frame
  have pool := run.pool.sub fun _ => BestStore.coins_sub
  have sub : Covered [(q 2 + 8#64, 40)] (bestLocals u) := by rw [top]; region
  refine run.toBestState.renew lib (rs := [(q 2 + 8#64, 40)]) (coins.check S q m s.coins c B
    c.chain (run.now.ready_pool (qs := []) pool .refl link top run.thread (by rw [top]; region)
      (by rw [top]; region) (fun _ mem => nomatch mem) deep cheap (by rw [top]; go_separate))
    pool.able (by rw [top]; region) self chain run.coins settled block view flag passes genesis
    code) sub cheap fun q' heap ⟨verdict, yes, no⟩ state spares frozen => ?_
  rw [top] at spares
  by_cases ok : C.accepts (C.after c.chain) B
  · obtain ⟨cs, k, le, fresh, held⟩ := yes ok
    exact next _ _ q' heap ⟨verdict, cs, k, le, rfl, fun _ => rfl, fun no => absurd ok no⟩
      ⟨state cs fresh, held⟩ (by region) frozen
  · obtain ⟨cs, k, le, fresh, held⟩ := no ok
    exact next _ _ q' heap ⟨verdict, cs, k, le, rfl, fun yes => absurd yes ok, fun _ => rfl⟩
      ⟨state cs fresh, held⟩ (by region) frozen

/-- `countSpentOutputs` counts the inputs of a block. -/
theorem BestRun.count {n : Nat} (run : BestRun G V C S A old u i v s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C (u 10)) (code : Linked G.p C.code m)
    (deep : C.deep ≤ depth) (block : c.blocks (q 10) B n) (some : B.txs.val ≠ [])
    (link : (q 1).toNat % 2 = 0) (cheap : C.cost (c.count + B.size) ≤ e)
    (next : BestTurns G V C S A old u i v t l W depth (e - C.cost (c.count + B.size)) m (q 1)
      (fun s' c' q' _ => q' 10 = BitVec.ofNat 64 (spendCount B) ∧ ∃ cs k,
        k ≤ c.count + B.size ∧ s' = { s with coins := cs } ∧ c' = { c with count := k }) post) :
    Leads G.p G.lib ⟨0x2dd748#64, q, m⟩ post := by
  have top := run.top
  have frame := run.rest.frame
  have pool := run.pool.sub fun _ => BestStore.coins_sub
  have sub : Covered [(q 2 + 8#64, 8)] (bestLocals u) := by rw [top]; region
  refine run.toBestState.renew lib (rs := [(q 2 + 8#64, 8)]) (coins.count S q m s.coins c B n
    (run.now.ready_pool (qs := []) pool .refl link top run.thread (by rw [top]; region)
      (by rw [top]; region) (fun _ mem => nomatch mem) deep cheap (by rw [top]; go_separate))
    pool.able (by rw [top]; region) run.coins block some code) sub cheap
    fun q' heap ⟨value, cs, k, le, fresh, held⟩ state spares frozen => ?_
  rw [top] at spares
  exact next _ _ q' heap ⟨value, cs, k, le, rfl, rfl⟩ ⟨state cs fresh, held⟩ (by region) frozen

end BtcLean.Impl.ISA.RV64.Chain
