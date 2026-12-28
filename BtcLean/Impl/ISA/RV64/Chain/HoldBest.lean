import BtcLean.Impl.ISA.RV64.Chain.BestCode
import BtcLean.Impl.ISA.RV64.Chain.BestGiven
import BtcLean.Impl.ISA.RV64.Chain.BestLibs
import BtcLean.Impl.ISA.RV64.Chain.BlockSettled
import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectWhole
import BtcLean.Impl.ISA.RV64.Chain.Go.Prefix
import BtcLean.Impl.ISA.RV64.Chain.HoldMove

/-!
  # The call of connectBestChain

  Checked claims:
  * `HoldRun.renew`: a call that can change the best chain, the index and the coins leaves a new
    storage behind. The caller goes on with it.
  * `HoldRun.best`: the best chain behind connectBestChain is the first choice, if the chain of the
    new block connects.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n : List (Word × Nat)} {s : BestStore} {t pc : Word} {W : Word → Word}
  {l : List BlockHeader} {c : CoinState} {depth e k j : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {out : (Nat → Word) → Memory → Prop} {a g w x y : Word} {d : Nat}
  {B : BtcLean.Block} {bs : List BtcLean.Block}

/-- A call can change the best chain, the index and the coins. -/
theorem HoldRun.renew (run : HoldRun G V C S H f n s t l W c depth e q m)
    (args : Covered [holdArgs H.sp] f) (small : j ≤ 56)
    (call : Leads G.p G.lib ⟨pc, q, m⟩ (Returned G ⟨pc, q, m⟩
      ([(q 2 + 8#64, j), (H.i + 24#64, 24), (H.i + 56#64, 8), (H.v, 32)] ++ s.ranges) k out))
    (cheap : k ≤ e)
    (next : ∀ q' heap, out q' heap →
      (∀ s' t' l' W' c', BestAfter G V C S m heap s.ranges H.b H.i H.v s' t' l' W' c' →
        HoldRun G V C S H f n s' t' l' W' c' depth (e - k) q' heap) →
      Spares f [holdArgs H.sp] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) : Leads G.p G.lib ⟨pc, q, m⟩ post := by
  obtain ⟨w, inside, part⟩ := args _ (.head _)
  have first : Part (q 2 + 8#64, j) (holdArgs H.sp) := by
    rw [run.top]
    exact .head small
  have sub : Covered [(q 2 + 8#64, j), (H.i + 24#64, 24), (H.i + 56#64, 8), (H.v, 32)]
      (holdRanges H.i H.v f) := fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨w, .tail _ (.tail _ (.tail _ inside)), first.trans part⟩
    · exact ⟨_, .head _, .refl⟩
    · exact ⟨_, .tail _ (.head _), .refl⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), .refl⟩
  have inner : Covered (holdRanges H.i H.v f) (holdRanges H.i H.v f ++ H.kept) :=
    fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩
  obtain ⟨one, two, three, -⟩ := run.fixed (rs := f) fun r mem => ⟨r, mem, .refl⟩
  refine leads_renew run.now run.pool .nil (fun _ _ _ mem => nomatch mem) call .refl run.top
    run.thread sub (fun r mem => (sub r mem).imp fun u one => one.imp_left
      (List.mem_append_left _)) inner cheap
    fun q' heap top thread _ now _ spares ⟨renew, _, _, result⟩ frozen => ?_
  have quiet : ∀ r ∈ H.kept, Same r m heap := fun r mem x hit =>
    spares r (List.mem_append_right _ mem) x hit (outside_iff.mpr fun u at_ other => by
      obtain ⟨w, one, part⟩ := sub u at_
      exact run.clear r mem w one x hit (part x other))
  refine next q' heap result (fun s' t' l' W' c' after => ?_) (fun r mem x hit off => ?_) frozen
  · obtain ⟨own, _, new⟩ := renew _ after.fresh
    exact ⟨⟨now, own, fun r mem => (new r mem).trace run.fresh,
      run.site, run.off, run.apart, run.clear, same_all run.quiet quiet, top, thread,
      after.index⟩, after.coins⟩
  · refine spares r (List.mem_append_left _ (mem_ranges.mpr (.inr mem))) x hit
      (outside_iff.mpr fun u at_ other => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at at_
    rcases at_ with rfl | rfl | rfl | rfl
    · exact outside_iff.mp off _ (.head _) (first x other)
    · exact one r mem x other hit
    · exact two r mem x other hit
    · exact three r mem x other hit

/-- `connectBestChain` compares the chain of the new block with the best chain. The premise
`connects` says that the chain of the new block connects if it has more work. -/
theorem HoldRun.best (run : HoldRun G V C S H f n s t (C.after c.chain).headers W c depth e q m)
    (libs : BestLibs G V C H.b g w) (given : BestGiven G V S H.b H.i H.v g w)
    (code : BestCode G C m) (args : Covered [holdArgs H.sp] f)
    (spill : Owned G.p.readable G.p.writable 8 (holdArgs H.sp)) (deep : G.deep + 1176 ≤ d)
    (deep' : C.deep + 664 ≤ d) (split : d + 288 ≤ depth) (link : (q 1).toNat % 2 = 0)
    (arg : q 10 = H.b) (node : q 11 = a) (box : q 12 = x) (slow : q 13 &&& 1#64 = 0#64)
    (choice : ChainChoice G C S s.status c.stored y W a t c.chain)
    (known : KnownAt G C S s.status c.stored y a (B :: bs)) (settled : c.ahead = none)
    (block : c.blocks x B (bs.length + 1)) (few : bs.length + 1 < 2 ^ 27)
    (few' : c.chain.length < 2 ^ 27) (shown : Shown G.p.readable 8 (x, 8))
    (own : Within S.I (x, 8)) (shown' : Shown G.p.readable 1 (S.data x, 1))
    (previous : Text G S (S.data x + 4#64) B.header.prevBlockHash.bytes)
    (connects : chainWork (C.after c.chain).headers < chainWork (C.after (B :: bs)).headers →
      Accepted C (B :: bs))
    (cheap : chosenCost G V C c.count s.dirty.card (B :: bs) c.chain ≤ e)
    (next : ∀ s' t' W' c' q' heap, (BlockSettled G C S a y s s' t' W W' c c' (B :: bs) q' ∧
        c'.count ≤ chosenCount C c.count (B :: bs) c.chain ∧ (s.dirty = ∅ → s'.dirty = ∅)) →
      HoldRun G V C S H f n s' t' (C.after c'.chain).headers W' c' depth
        (e - chosenCost G V C c.count s.dirty.card (B :: bs) c.chain) q' heap →
      Spares f [holdArgs H.sp] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64BestConnectBase, q, m⟩ post := by
  have top := run.top
  subst node box
  obtain ⟨t', o', f', logger⟩ := given.logger
  obtain ⟨d', db⟩ := given.database
  have part : Part (q 2 + 8#64, 24) (holdArgs H.sp) := by
    rw [top]
    exact .head (by decide)
  have ready : Ready G S q m (bestRanges q H.i H.v) ([] ++ s.ranges) (d + 288)
      (chosenCost G V C c.count s.dirty.card (B :: bs) c.chain) := by
    refine run.toHoldState.start (qs := []) link args (fun r mem => ?_) (fun _ mem => nomatch mem)
      (fun _ => id) split cheap ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), part⟩
      · exact ⟨_, .head _, .refl⟩
      · exact ⟨_, .tail _ (.head _), .refl⟩
      · exact ⟨_, .tail _ (.tail _ (.head _)), .refl⟩
    · obtain ⟨one, two, three, -⟩ := run.fixed args
      have p₁ := List.pairwise_cons.mp run.apart
      have p₂ := List.pairwise_cons.mp p₁.2
      refine separate_of ?_ fun _ _ _ mem => nomatch mem
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
      exact ⟨⟨((one _ (.head _)).mono_right part).symm, ((two _ (.head _)).mono_right part).symm,
        ((three _ (.head _)).mono_right part).symm⟩, ⟨p₁.1 _ (.head _), p₁.1 _ (.tail _ (.head _))⟩,
          p₂.1 _ (.head _)⟩
  refine run.renew args (j := 24) (by decide) (leads_connectBest libs.rt libs.big libs.blocks
    libs.index (arg ▸ libs.coins) (arg ▸ libs.undo) db libs.works given.switches given.types
    given.logs given.list given.element given.closure given.output logger code.best code.jumps
    code.locks code.index code.views code.connect code.switch code.verify code.coins deep deep'
    ready run.pool.able (top ▸ owned_prefix spill (by decide) rfl)
    (arg ▸ given.site) run.off (arg ▸ given.store)
    (arg ▸ given.cache) (arg ▸ given.cacheOwn) run.index (arg ▸ run.coins) choice known settled
    block libs.complete libs.limit few few' shown own shown' previous slow connects le_rfl) cheap
    fun q' heap ⟨s', t', W', c', out⟩ state spares frozen => ?_
  obtain ⟨after, choice, status, stored, blocks, settled, count, answer, chain, marked,
    clean⟩ := out
  exact next s' t' W' c' q' heap ⟨⟨choice, status, stored, blocks, settled,
    answer, chain, marked⟩, count, clean⟩
      (state _ _ _ _ _ (arg ▸ after)) spares frozen

end BtcLean.Impl.ISA.RV64.Chain
