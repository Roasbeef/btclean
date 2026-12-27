import BtcLean.Impl.ISA.RV64.Chain.Go.Pool
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # Calls of functions that own any number of ranges

  A map can lie in any number of ranges. A function that changes a map gets
  these ranges from its caller. They stay in a `Pool` during its run.

  The tactic `go_keep pool h with q heap pat` calls a function with the theorem
  `h` like `go_call`. The pool and its bytes stay as they are, and the pattern
  gets both facts first.

  Checked claims:
  * `Ready.known`, `Now.widen` and `Ready.pool`: the ranges at the entry are the
    known ones and a pool.
  * `Now.ready_pool`: a callee can rely on the pool.
  * `leads_renew`: a callee can change the pool and return new ranges for it.
    Another pool stays as it is.
  * `leads_keep`: a call that does not know the pool keeps it.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {sp pc base : Word}
  {depth d k cost : Nat} {w l new hs ks rs qs ws : List (Word × Nat)} {s : Word × Nat}
  {m m' : Memory}
  {r : Nat → Word} {post : Btcd.RiscV.State → Prop} {out : (Nat → Word) → Memory → Prop}

private theorem separate_part (h : Separate rs (l ++ hs)) :
    Separate rs l ∧ ∀ s ∈ hs, Away s rs := by
  induction rs with
  | nil => exact ⟨trivial, fun _ _ _ mem => (nomatch mem)⟩
  | cons s rs ih =>
    obtain ⟨one, more⟩ := ih h.2
    refine ⟨⟨fun t mem => h.1 t ?_, one⟩, fun t mem => away_cons (fun x hit other => ?_)
      (more t mem)⟩
    · rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ (List.mem_append_left _ mem)
    · exact h.1 t (List.mem_append_right _ (List.mem_append_right _ mem)) x other hit

/-- The function may also use only the known ranges. -/
theorem Ready.known (h : Ready G S r m rs (l ++ hs) depth cost) : Ready G S r m rs l depth cost :=
  { h with
    shown := fun s mem => h.shown s (List.mem_append_left _ mem)
    separate := (separate_part h.separate).1 }

/-- The caller may have given more ranges to the function. -/
theorem Now.widen (h : Now G S ⟨base, ws, cost, m⟩ sp depth w l new k m') :
    Now G S ⟨base, ws ++ hs, cost, m⟩ sp depth w l new k m' :=
  { h with
    mine := fun s mem x hit safe off => h.mine s mem x hit safe
      (outside_iff.mpr fun q one => outside_iff.mp off q (List.mem_append_left _ one))
    kept := fun x safe off => h.kept x safe
      (outside_iff.mpr fun q one => outside_iff.mp off q (List.mem_append_left _ one)) }

/-- The other ranges are a pool if the function may write them. -/
theorem Ready.pool {n : Nat} (h : Ready G S r m rs (l ++ hs) depth cost)
    (able : ∀ s ∈ hs, Able G S s) (away : ∀ s ∈ hs, Away s l) (fit : n ≤ depth)
    (at_ : sp = r 2 - BitVec.ofNat 64 n) :
    Pool G S ⟨r 2, rs ++ hs, cost, m⟩ sp ((sp, n) :: (rs ++ l)) hs m where
  able := able
  held s mem := (h.shown s (List.mem_append_right _ mem)).deeper (by
    have := h.stack.low
    rw [at_, frame_nat (by omega)]
    omega)
  mine s mem x hit _ off := outside_iff.mp off s (List.mem_append_right _ mem) hit
  away s mem := by
    refine away_cons (fun x one two => ?_) fun t one => ?_
    · rw [at_] at two
      exact h.frame fit s (List.mem_append_right _ (List.mem_append_right _ mem)) x two one
    · exact (List.mem_append.mp one).elim ((separate_part h.separate).2 s mem t) (away s mem t)

/-- Two parts of a pool. -/
theorem Pool.split (h : Pool G S A sp l (hs ++ ks) m) :
    Pool G S A sp l hs m ∧ Pool G S A sp l ks m :=
  ⟨⟨fun s mem => h.able s (List.mem_append_left _ mem),
      fun s mem => h.held s (List.mem_append_left _ mem),
      fun s mem => h.mine s (List.mem_append_left _ mem),
      fun s mem => h.away s (List.mem_append_left _ mem)⟩,
    ⟨fun s mem => h.able s (List.mem_append_right _ mem),
      fun s mem => h.held s (List.mem_append_right _ mem),
      fun s mem => h.mine s (List.mem_append_right _ mem),
      fun s mem => h.away s (List.mem_append_right _ mem)⟩⟩

/-- Two pools are one. -/
theorem Pool.join (h : Pool G S A sp l hs m) (h' : Pool G S A sp l ks m) :
    Pool G S A sp l (hs ++ ks) m where
  able s mem := (List.mem_append.mp mem).elim (h.able s) (h'.able s)
  held s mem := (List.mem_append.mp mem).elim (h.held s) (h'.held s)
  mine s mem := (List.mem_append.mp mem).elim (h.mine s) (h'.mine s)
  away s mem := (List.mem_append.mp mem).elim (h.away s) (h'.away s)

/-- An unchanged pool is a case of a renewed pool. -/
theorem Pool.fresh (h : Pool G S A sp l hs m) (start : Memory) :
    ∀ s ∈ hs, Fresh G start m hs s := fun s mem x hit =>
  ⟨(h.able s mem x hit).1, (h.able s mem x hit).2.1, (h.held s mem x hit).live,
    fun _ => ⟨s, mem, hit⟩⟩

/-- A pool that avoids more ranges. -/
theorem Pool.more (h : Pool G S A sp l hs m) (far : ∀ t ∈ hs, Away t qs) :
    Pool G S A sp (l ++ qs) hs m where
  able := h.able
  held := h.held
  mine := h.mine
  away s mem t one := (List.mem_append.mp one).elim (h.away s mem t) (far s mem t)

/-- An input meets no range of the pool. -/
theorem Pool.input (h : Pool G S A sp l hs m) (own : Within S.I s) :
    Pool G S A sp (s :: l) hs m where
  able := h.able
  held := h.held
  mine := h.mine
  away t mem := List.forall_mem_cons.mpr
    ⟨fun x hit other => (h.able t mem x hit).2.2 (own x other), h.away t mem⟩

/-- The bytes of a pool are in use. -/
theorem Pool.live (h : Pool G S A sp l hs m) : ∀ t ∈ hs, ∀ x, Hits t x → G.heap.live m x :=
  fun t mem x hit => (h.held t mem x hit).live

/-- A new object meets no range of the pool. -/
theorem Pool.cons (h : Pool G S A sp l hs m') (fresh : Fresh G m m' [] s)
    (live : ∀ t ∈ hs, ∀ x, Hits t x → G.heap.live m x) : Pool G S A sp (s :: l) hs m' where
  able := h.able
  held := h.held
  mine := h.mine
  away t mem := List.forall_mem_cons.mpr ⟨fun x hit hit' => by
    obtain ⟨_, none, _⟩ := (fresh x hit').2.2.2 (live t mem x hit)
    exact (nomatch none), h.away t mem⟩

/-- A new object meets no range of the pool, also if the function has written to
its other ranges before the call. -/
theorem Pool.cons_stores {m₁ : Memory} (h : Pool G S A sp l hs m') (was : Pool G S A sp qs hs m)
    (able : ∀ r ∈ w, Able G S r) (stores : Changes w m m₁) (fresh : Fresh G m₁ m' [] s) :
    Pool G S A sp (s :: l) hs m' :=
  h.cons fresh fun t mem x hit => by
    rw [live_same able stores]
    exact was.live t mem x hit

/-- One range of a pool joins the known ranges. -/
theorem Now.take (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l (s :: hs) m) :
    Now G S A sp depth (w ++ [s]) (l ++ [s]) new k m :=
  now.with_pool (hs := [s]) ⟨fun _ mem => pool.able _ (List.mem_singleton.mp mem ▸ .head _),
    fun _ mem => pool.held _ (List.mem_singleton.mp mem ▸ .head _),
    fun _ mem => pool.mine _ (List.mem_singleton.mp mem ▸ .head _),
    fun _ mem => pool.away _ (List.mem_singleton.mp mem ▸ .head _)⟩

/-- A new range that a call leaves alone stays new. -/
theorem Fresh.last {m'' : Memory} (h : Fresh G m m' rs s)
    (held : Held G sp m'' s) : Fresh G m m'' rs s := fun x hit =>
  ⟨(h x hit).1, (h x hit).2.1, (held x hit).live, (h x hit).2.2.2⟩

/-- A pool that avoids fewer ranges. -/
theorem Pool.less (h : Pool G S A sp l hs m) (sub : Covered qs l) : Pool G S A sp qs hs m where
  able := h.able
  held := h.held
  mine := h.mine
  away s mem t one x hit other := by
    obtain ⟨q, at_, part⟩ := sub t one
    exact h.away s mem q at_ x hit (part x other)

/-- A callee can rely on the pool. -/
theorem Now.ready_pool (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l hs m)
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (sub : Covered rs w) (use : Covered rs l) (show_ : Covered qs l)
    (deep : d ≤ depth) (cheap : cost ≤ k) (separate : Separate rs qs) :
    Ready G S r m' rs (qs ++ hs) d cost := by
  have left {v : List (Word × Nat)} (h : Covered v l) : Covered v (l ++ hs) := fun s mem => by
    obtain ⟨q, one, part⟩ := h s mem
    exact ⟨q, List.mem_append_left _ one, part⟩
  refine (now.with_pool pool).ready (stores.mono fun _ => List.mem_append_left _) link top thread
    (fun s mem => ?_) (left use) (fun s mem => ?_) deep cheap ?_
  · obtain ⟨q, one, part⟩ := sub s mem
    exact ⟨q, List.mem_append_left _ one, part⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact left show_ s mem
    · exact ⟨s, List.mem_append_right _ mem, .refl⟩
  · clear sub
    induction rs with
    | nil => trivial
    | cons s rs ih =>
      refine ⟨fun t mem => ?_, ih (fun t mem => use t (.tail _ mem)) separate.2⟩
      rw [← List.append_assoc] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact separate.1 t mem
      · obtain ⟨q, one, part⟩ := use s (.head _)
        exact fun x hit other => pool.away t mem q one x other (part x hit)

/-- A callee changes one pool. Its new ranges are new objects or parts of the old
ones. The other pool stays as it is. -/
theorem leads_renew (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l hs m)
    (other : Pool G S A sp l ks m) (far : ∀ s ∈ hs, Away s ks)
    (call : Leads G.p G.lib ⟨pc, r, m'⟩ (Returned G ⟨pc, r, m'⟩ (rs ++ hs) cost out))
    (stores : Changes w m m') (top : r 2 = sp) (thread : r 27 = G.thread)
    (sub : Covered rs w) (use : Covered rs l) (inner : Covered w l) (cheap : cost ≤ k)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - cost) heap → Still S.I S.start heap → Spares l rs m' heap →
      ((∀ hs', (∀ s ∈ hs', Fresh G m' heap hs s) → Pool G S A sp l hs' heap ∧
        (∀ s ∈ hs', Away s ks) ∧ ∀ s ∈ hs', Fresh G A.mem heap hs s) ∧ Pool G S A sp l ks heap ∧
        (∀ s ∈ ks, Same s m heap) ∧ out q heap) → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m'⟩ post := by
  have both := (now.with_pool pool).with_pool (other.less (qs := l ++ []) (by
    rw [List.append_nil]; exact fun s mem => ⟨s, mem, .refl⟩))
  have wide : Covered (rs ++ hs) (w ++ hs ++ ks) := fun s mem => by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨q, one, part⟩ := sub s mem
      exact ⟨q, List.mem_append_left _ (List.mem_append_left _ one), part⟩
    · exact ⟨s, List.mem_append_left _ (List.mem_append_right _ mem), .refl⟩
  refine leads_go both call (stores.mono fun s mem =>
    List.mem_append_left _ (List.mem_append_left _ mem)) top thread wide cheap
    fun q heap top thread was after still spares out frozen => ?_
  have was' := was.drop_pool
  have out_rs {s x} (mem : s ∈ l) (hit : Hits s x) (off : Outside rs x) :
      Outside (rs ++ hs) x := outside_iff.mpr fun q one other => by
    rcases List.mem_append.mp one with one | one
    · exact outside_iff.mp off q one other
    · exact pool.away q one s mem x other hit
  refine next q heap top thread was'.drop_pool after.drop_pool.drop_pool still
    (fun s mem x hit off => spares s (List.mem_append_left _ (List.mem_append_left _ mem)) x hit
      (out_rs mem hit off)) ⟨fun hs' fresh => ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, out⟩ frozen
  · exact fun s mem => (Now.join was' after.drop_pool (fresh s mem)
      (fun o one => ⟨o, List.mem_append_right _ one, .refl⟩)
      fun o one => ⟨o, List.mem_append_right _ one, .refl⟩).able s (.head _)
  · exact fun s mem => (Now.join was' after.drop_pool (fresh s mem)
      (fun o one => ⟨o, List.mem_append_right _ one, .refl⟩)
      fun o one => ⟨o, List.mem_append_right _ one, .refl⟩).held s (.head _)
  · exact fun s mem => (Now.join was' after.drop_pool (fresh s mem)
      (fun o one => ⟨o, List.mem_append_right _ one, .refl⟩)
      fun o one => ⟨o, List.mem_append_right _ one, .refl⟩).mine s (.head _)
  · exact fun s mem => was'.away (fresh s mem)
      (fun q one => ⟨q, List.mem_append_left _ one, .refl⟩) pool.away
  · exact fun s mem => was.away (fresh s mem)
      (fun q one => ⟨q, List.mem_append_right _ one, .refl⟩) far
  · exact fun s mem x hit =>
      ⟨(fresh s mem x hit).1, (fresh s mem x hit).2.1, (fresh s mem x hit).2.2.1, fun use =>
        (fresh s mem x hit).2.2.2 (was.live x use)⟩
  · exact { other with held := fun s mem => after.held s (List.mem_append_right _ mem) }
  · intro s mem x hit
    refine Eq.trans ?_ (other.same inner stores s mem x hit)
    refine spares s (List.mem_append_right _ mem) x hit (outside_iff.mpr fun q one other' => ?_)
    rcases List.mem_append.mp one with one | one
    · obtain ⟨u, two, part⟩ := use q one
      exact other.away s mem u two x hit (part x other')
    · exact far q one s mem x other' hit

/-- A call that does not know the pool keeps it. -/
theorem leads_keep (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l hs m)
    (call : Leads G.p G.lib ⟨pc, r, m'⟩ (Returned G ⟨pc, r, m'⟩ rs cost out))
    (stores : Changes w m m') (top : r 2 = sp) (thread : r 27 = G.thread)
    (sub : Covered rs w) (use : Covered rs l) (inner : Covered w l) (cheap : cost ≤ k)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - cost) heap → Still S.I S.start heap → Spares l rs m' heap →
      Pool G S A sp l hs heap ∧ (∀ s ∈ hs, Same s m heap) ∧ out q heap → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m'⟩ post :=
  leads_pool now pool call stores top thread sub use cheap
    fun q heap top thread was after still spares out frozen =>
      next q heap top thread was after still spares ⟨out.1, fun s mem x hit =>
        (out.2.1 s mem x hit).trans (pool.same inner stores s mem x hit), out.2.2⟩ frozen

/-- Call a function with the given theorem. The pool stays as it is. The
hypothesis `bytes` says that its ranges have the same bytes. -/
elab "go_keep " pool:ident spec:term " with " q:ident heap:ident pat:rcasesPat : tactic => do
  let some decl ← lastFact ``Now | throwError "no hypothesis `Now`"
  let others := (← getGoals).tail
  let now := mkIdent decl.userName
  let owned ← withMainContext do getLocalDeclFromUserName pool.getId
  let rest ← applyWith (← getMainGoal) ``leads_keep
    [(`now, decl.toExpr), (`pool, owned.toExpr)] []
  let some call := rest.find? `call | throwError "no call"
  let some next := rest.find? `next | throwError "no rest"
  setGoals [call]
  evalTactic (← `(tactic| apply $spec))
  let conditions ← getGoals
  let open_ ← settleCall now
    (conditions ++ [`stores, `top, `thread, `sub, `use, `inner, `cheap].filterMap rest.find?)
  setGoals [next]
  clearNamed [`still]
  let id := mkIdent
  evalTactic (← `(tactic|
    (clear $now $pool
     intro $q $heap top thread $(id `was) $(id `now) $(id `still) $(id `spares) out frozen
     obtain ⟨$pool, $(id `bytes), out⟩ := out
     replace out := And.intro out True.intro
     try simp only [↓readPut, readKnown, subLiteral, addLiterals, BitVec.add_assoc,
       BitVec.add_zero] at $(id `spares):ident out
     rv_transport frozen
     simp only [↓readPut, readKnown]
     obtain ⟨$pat, -⟩ := out
     go_new)))
  setGoals (open_ ++ (← getGoals) ++ others)

end BtcLean.Impl.ISA.RV64.Go
