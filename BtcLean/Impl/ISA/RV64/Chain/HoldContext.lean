import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockContext
import BtcLean.Impl.ISA.RV64.Chain.ContextGiven
import BtcLean.Impl.ISA.RV64.Chain.JoinStore
import BtcLean.Impl.ISA.RV64.Chain.NewBlock

/-!
  # The call of btcd's checkBlockContext in a function that owns the best chain

  The function fills the caches of the new block. Behind it, the block belongs to the storage of
  the coins.

  Checked claims:
  * `HoldRun.context`: the call.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open BtcLean.Consensus
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n ms ws rs hs : List (Word × Nat)} {s : BestStore} {t pc p x w₁ w₂ : Word}
  {l : List BlockHeader} {W : Word → Word} {c : CoinState} {depth d e k : Nat} {q : Nat → Word}
  {m : Memory} {post : State → Prop} {st : ChainState} {B : BtcLean.Block} {bs : List Word}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop}

/-- A callee may write ranges that the function had only read so far. -/
theorem HoldRun.lend (run : HoldRun G V C S H f n s t l W c depth e q m)
    (grants : Grants G S H (ws ++ hs)) (link : (q 1).toNat % 2 = 0) (sub : Covered rs f)
    (deep : d ≤ depth) (cheap : k ≤ e) (one : Separate rs []) (two : ws.Pairwise Apart)
    (three : ∀ r ∈ ws, Away r hs) : Ready G S q m (rs ++ ws) hs d k := by
  have kept {r : Word × Nat} (mem : r ∈ ws ++ hs) : r ∈ H.kept := (grants r mem).1
  have wide : Covered rs (holdRanges H.i H.v f) := fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    exact ⟨u, .tail _ (.tail _ (.tail _ one)), part⟩
  have cross : ∀ r ∈ rs, Away r (ws ++ hs) := fun r mem u at_ x hit other => by
    obtain ⟨v, inside, part⟩ := wide r mem
    exact run.clear u (kept at_) v inside x other (part x hit)
  have pairs : rs.Pairwise Apart := by
    clear * - one
    induction rs with
    | nil => exact .nil
    | cons r rs ih => exact .cons (fun u mem => one.1 u (List.mem_append_left _ mem)) (ih one.2)
  have ready : Ready G S q m rs (ws ++ hs) d k := run.now.ready .refl link run.top run.thread wide
    (fun r mem => by
      obtain ⟨u, one, part⟩ := wide r mem
      exact ⟨u, List.mem_append_left _ one, part⟩)
    (fun r mem => ⟨r, List.mem_append_right _ (kept mem), .refl⟩) deep cheap
    (separate_of pairs cross)
  exact { ready with
    able := fun r mem => (List.mem_append.mp mem).elim (ready.able r) fun mem =>
      (grants r (List.mem_append_left _ mem)).2.1
    held := fun r mem => (List.mem_append.mp mem).elim (ready.held r) fun mem =>
      ready.shown r (List.mem_append_left _ mem)
    shown := fun r mem => ready.shown r (List.mem_append_right _ mem)
    separate := separate_of (List.pairwise_append.mpr ⟨pairs, two, fun r mem u at_ =>
        cross r mem u (List.mem_append_left _ at_)⟩) fun r mem =>
      (List.mem_append.mp mem).elim (fun mem u at_ => cross r mem u (List.mem_append_right _ at_))
        (three r) }

/-- An error or no error. -/
private theorem outcome_cases {verdict : Option Nat → Prop} {rule new : Prop} {error : Word}
    (h : BlockContextOutcome verdict false rule new error) :
    error = ruleErrorTable ∧ BlockContextOutcome verdict false rule True ruleErrorTable ∨
      error = 0#64 ∧ BlockContextOutcome verdict false rule True 0#64 ∧ new := by
  cases h with
  | header code bad eq => exact .inl ⟨eq, .header code bad rfl⟩
  | skip _ quick _ => cases quick
  | pass fine slow holds new nil => exact .inr ⟨nil, .pass fine slow holds trivial rfl, new⟩
  | fail fine slow breaks eq => exact .inl ⟨eq, .fail fine slow breaks rfl⟩

set_option maxRecDepth 65536 in
/-- The function checkBlockContext gets the BlockChain, the new block, the node of its parent and
flags. If there is no error, then the new block joins the storage of the coins. -/
theorem HoldRun.context
    (run : HoldRun G V C S H ((x + 8#64, 64) :: f) n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (code : BlockContextCode G m)
    (given : ContextGiven G C S H.b p st.headers w₁ w₂ good last)
    (block : NewBlock G C S c.stored x bs B) (lends : Lends G C S H.b x B)
    (store : JoinStore G S H x bs hs ms s.ranges) (chain : ChainAt G S p st.headers)
    (some : st.headers ≠ []) (caches : List.Forall₂ (Caches G m hs) bs B.txs.val)
    (cells : BlockCells G S m hs x B st.height)
    (word : readLE m (H.b + 240#64) 8 = w₁) (word' : readLE m (H.b + 248#64) 8 = w₂)
    (args : Covered [(H.sp + 8#64, 32), (H.b + 240#64, 16)] f)
    (apart : Apart (H.sp + 8#64, 32) (H.b + 240#64, 16))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 8#64, 32)) (deep : G.deep + 1016 ≤ depth)
    (a₀ : q 10 = H.b) (a₁ : q 11 = x) (a₂ : q 12 = p) (slow : q 13 &&& 1#64 = 0#64)
    (link : (q 1).toNat % 2 = 0) (cheap : contextCost G B.txs.val ≤ e)
    (pass : ∀ new q' heap, q' 10 = 0#64 ∧ BlockPasses C.pow C.params st B →
      HoldRun G V C S { H with kept := ms } f n
        { s with coins := blockRanges x bs (hs ++ new) ++ s.coins } t l W
        { c with blocks := fun y B' n' => c.blocks y B' n' ∨ y = x ∧ B' = B ∧ n' = st.height }
        depth (e - contextCost G B.txs.val) q' heap →
      Spares f [(H.sp + 8#64, 32), (H.b + 240#64, 16)] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post)
    (fail : ∀ q' heap, q' 10 = ruleErrorTable ∧ ContextAnswer C st B good last ruleErrorTable →
      HoldRun G V C S { H with kept := ms } f n s t l W c depth (e - contextCost G B.txs.val) q'
        heap →
      Spares f [(H.sp + 8#64, 32), (H.b + 240#64, 16)] m heap → Frozen G.p m heap →
      Leads G.p G.lib ⟨q 1, q', heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64BlockContextBase, q, m⟩ post := by
  obtain ⟨grants, kept, first, off, -, far, far', pairs, away⟩ := store
  obtain ⟨h', l', eq⟩ := List.exists_cons_of_ne_nil some
  obtain ⟨w₀, o₀, f₀, logger⟩ := given.logger
  have size : st.headers.length = l'.length + 1 := by rw [eq]; rfl
  have height : st.height = l'.length + 1 := size
  obtain ⟨tx, rest, txs, base⟩ : ∃ tx rest, B.txs.val = tx :: rest ∧ tx.Coinbase := by
    have first := block.body.first
    unfold Block.FirstIsCoinbase at first
    split at first
    · exact ⟨_, _, by assumption, first⟩
    · exact first.elim
  have top := run.top
  have sub : Covered [(q 2 + 8#64, 32), (q 10 + 240#64, 16)] ((x + 8#64, 64) :: f) := by
    rw [top, a₀]
    exact fun r mem => (args r mem).imp fun u h => ⟨.tail _ h.1, h.2⟩
  have order : Separate [(q 2 + 8#64, 32), (q 10 + 240#64, 16)] [] := by
    rw [top, a₀]
    exact ⟨List.forall_mem_singleton.mpr apart, fun _ mem => (nomatch mem), trivial⟩
  subst a₁ a₂
  have call := leads_blockContext (P := headerParams C.pow C.params) (fast := false)
    (csv := C.params.scriptFlags.checkSequenceVerifyHeight)
    (segwit := C.params.scriptFlags.segwitHeight) given.libs code logger
    (a₀ ▸ size ▸ given.delay) (a₀ ▸ size ▸ given.witness)
    (run.lend grants link sub (d := G.deep + 808 + 208) (by omega) cheap order pairs away)
    (by rw [top]; exact spill) block.box block.boxes block.size caches txs base given.null
    ⟨eq ▸ chain, rfl⟩ slow (a₀ ▸ given.net) (a₀ ▸ given.versions) (a₀ ▸ given.checks)
    (by rw [a₀]; exact word) (by rw [a₀]; exact word') given.some given.bounds
    (eq ▸ given.valid) (eq ▸ given.fixed)
  rw [top, a₀] at sub call
  refine run.spend lib coins grants kept (fun r mem => first r (.tail _ mem)) far far' away call sub
    cheap fun q' heap answer run own same spares frozen => ?_
  rcases outcome_cases answer with ⟨table, bad⟩ | ⟨nil, fine, new, news⟩
  · obtain ⟨run', -, -⟩ := run.release
    refine fail q' heap ⟨table, ?_⟩ run' (fun r mem => spares r (.tail _ mem)) frozen
    rw [ContextAnswer, height, eq]
    exact bad
  obtain ⟨pool, facts, away'⟩ := own new news.fresh
  obtain ⟨run', pool', far₀⟩ := run.release
  have inside : (q 11 + 8#64, 64) ∈ holdRanges H.i H.v ((q 11 + 8#64, 64) :: f) :=
    .tail _ (.tail _ (.tail _ (.head _)))
  have clear : ∀ r ∈ boxCells bs ++ (hs ++ new), Apart (q 11 + 8#64, 64) r := fun r mem =>
    (pool.away r mem _ (List.mem_append_left _ inside)).symm
  have thin : Covered (holdRanges H.i H.v f ++ ms)
      (holdRanges H.i H.v ((q 11 + 8#64, 64) :: f) ++ ms) := fun r mem => by
    refine ⟨r, List.mem_append.mpr ((List.mem_append.mp mem).imp_left fun mem => ?_), .refl⟩
    exact mem_ranges.mpr ((mem_ranges.mp mem).imp_right (.tail _))
  have cells' : BlockCells G S heap (hs ++ new) (q 11) B st.height := by
    have still : Same (q 11 + 8#64, 64) m heap := fun y hit => spares _ (.head _) y hit
      (outside_iff.mpr fun u one other => ?_)
    · exact cells.same (fun y hit => still y ((show Part (q 11 + 8#64, 56) (q 11 + 8#64, 64) by
        region) y hit)) ((still.read (by region)).trans cells.height)
        (List.subset_append_left _ _) same
    · obtain ⟨v, at_, part⟩ := args u one
      have p₁ := List.pairwise_cons.mp run.apart
      have p₂ := List.pairwise_cons.mp p₁.2
      have p₃ := List.pairwise_cons.mp p₂.2
      exact (List.pairwise_cons.mp p₃.2).1 v at_ y hit (part y other)
  refine pass new q' heap ⟨nil, .of_context block.work block.body (good := good) (last := last)
    (error := 0#64) ?_ rfl⟩ (run'.gain (pool'.join (pool.less thin)) ?_ ?_ ?_ (lends heap s.coins
      (hs ++ new) bs c st.height run'.coins block.box cells' block.boxes news.caches ?_ ?_ ?_))
    (fun r mem => spares r (.tail _ mem)) frozen
  · rw [ContextAnswer, height, eq]
    exact fine
  · refine List.forall_mem_cons.mpr ⟨fun y hit => ?_, fun r mem => (facts r mem).1⟩
    obtain ⟨able, plain, -⟩ := pool'.able _ (.head _) y hit
    exact ⟨able, plain, (pool'.held _ (.head _) y hit).live, fun _ => ⟨_, first _ (.head _), hit⟩⟩
  · exact List.forall_mem_cons.mpr ⟨off, fun r mem => (facts r mem).2.1⟩
  · exact List.forall_mem_cons.mpr ⟨far₀, fun r mem => (facts r mem).2.2⟩
  · rw [blockRanges, List.append_nil]
    exact List.pairwise_cons.mpr ⟨fun r mem => clear r (List.mem_append_left _ mem), pairs⟩
  · rw [blockRanges, List.append_nil]
    refine List.forall_mem_cons.mpr ⟨fun r mem => clear r (List.mem_append_right _ mem),
      fun r mem u at_ => ?_⟩
    exact (List.mem_append.mp at_).elim (away r mem u) fun at_ =>
      (away' u at_ r (List.mem_append_left _ mem)).symm
  · exact List.forall_mem_cons.mpr ⟨fun u at_ => far₀ u (BestStore.coins_sub at_),
      fun r mem u at_ => (facts r mem).2.2 u (BestStore.coins_sub at_)⟩

end BtcLean.Impl.ISA.RV64.Chain
