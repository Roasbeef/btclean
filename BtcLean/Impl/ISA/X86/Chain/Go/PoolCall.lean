import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall
import BtcLean.Impl.ISA.X86.Chain.Go.SetCalls

/-!
  # Calls of functions that own any number of ranges on x86-64

  A map can lie in any number of ranges. A function that changes a map gets
  these ranges from its caller. They stay in a `Pool` during its run.

  The tactic `xgo_keep pool h with q heap pat` calls a function with the theorem
  `h` like `xgo_call`. The pool and its bytes stay as they are, and the pattern
  gets both facts first.

  Checked claims:
  * `Ready.known` and `Ready.pool`: the ranges at the entry are the known ones
    and a pool.
  * `ready_pool`: a callee can rely on the pool.
  * `leads_renew`: a callee can change the pool and return new ranges for it.
    Another pool stays as it is.
  * `leads_keep`: a call that does not know the pool keeps it.
-/

namespace BtcLean.Impl.ISA.X86.Go

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Able Activation Fresh Given Held Now Pool Separate applyWith clearNamed lastFact)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {sp pc fs : Word} {depth d k cost : Nat}
  {w l new hs ks rs qs : List (Word × Nat)} {m m' : Memory} {r : Nat → Word} {f : Flags}
  {post : State → Prop} {out : (Nat → Word) → Memory → Prop}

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

/-- The other ranges are a pool if the function may write them. They must not meet
the return address. -/
theorem Ready.pool {n : Nat} (h : Ready G S r m rs (l ++ hs) depth cost)
    (able : ∀ s ∈ hs, Able G.base S s) (away : ∀ s ∈ hs, Away s ((r 4, 8) :: l)) (fit : n ≤ depth)
    (at_ : sp = r 4 - BitVec.ofNat 64 n) :
    Pool G.base S ⟨r 4, rs ++ hs, cost, m⟩ sp ((sp, n) :: (rs ++ (r 4, 8) :: l)) hs m where
  able := able
  held s mem := (h.shown s (List.mem_append_right _ mem)).deeper (by
    have low : G.heap.floor + depth ≤ (r 4).toNat := h.stack.low
    rw [at_, RV64.Go.frame_nat (by omega)]
    omega)
  mine s mem x hit _ off := outside_iff.mp off s (List.mem_append_right _ mem) hit
  away s mem := by
    refine away_cons (fun x one two => ?_) fun t one => ?_
    · rw [at_] at two
      exact h.frame fit s (List.mem_append_right _ (.tail _ (List.mem_append_right _ mem))) x two
        one
    · exact (List.mem_append.mp one).elim ((separate_part h.separate).2 s mem t) (away s mem t)

/-- A callee can rely on the pool. -/
theorem ready_pool (now : Now G.base S A sp depth w l new k m) (pool : Pool G.base S A sp l hs m)
    (stores : Changes w m m') (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (free : Away (sp, 8) rs) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread) (sub : Covered rs w)
    (use : Covered rs l) (show_ : Covered qs l) (deep : d ≤ depth) (cheap : cost ≤ k)
    (separate : Separate rs qs) : Ready G S r m' rs (qs ++ hs) d cost := by
  have left {v : List (Word × Nat)} (h : Covered v l) : Covered v (l ++ hs) := fun s mem => by
    obtain ⟨q, one, part⟩ := h s mem
    exact ⟨q, List.mem_append_left _ one, part⟩
  refine leads_ready (now.with_pool pool) (stores.mono fun _ => List.mem_append_left _) link high
    free forward low_zero high_zero top thread (fun s mem => ?_) (left use) (fun s mem => ?_) deep
    cheap ?_
  · obtain ⟨q, one, part⟩ := sub s mem
    exact ⟨q, List.mem_append_left _ one, part⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact left show_ s mem
    · exact ⟨s, List.mem_append_right _ mem, .refl⟩
  · clear sub free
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
theorem leads_renew (now : Now G.base S A sp depth w l new k m) (pool : Pool G.base S A sp l hs m)
    (other : Pool G.base S A sp l ks m) (far : ∀ s ∈ hs, Away s ks)
    (call : Leads G.p G.lib ⟨pc, r, f, m', fs⟩
      (Returned G ⟨pc, r, f, m', fs⟩ (rs ++ hs) cost out))
    (stores : Changes w m m') (top : r 4 = sp) (sub : Covered rs w) (use : Covered rs l)
    (inner : Covered w l) (cheap : cost ≤ k)
    (next : ∀ q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - cost) heap → Still S.I S.start heap →
      Spares l rs m' heap →
      ((∀ hs', (∀ s ∈ hs', Fresh G.base m' heap hs s) → Pool G.base S A sp l hs' heap ∧
        (∀ s ∈ hs', Away s ks) ∧ ∀ s ∈ hs', Fresh G.base A.mem heap hs s) ∧
          Pool G.base S A sp l ks heap ∧
        (∀ s ∈ ks, Same s m heap) ∧ out q heap) → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ post := by
  have both := (now.with_pool pool).with_pool (other.less (qs := l ++ []) (by
    rw [List.append_nil]; exact fun s mem => ⟨s, mem, .refl⟩))
  have wide : Covered (rs ++ hs) (w ++ hs ++ ks) := fun s mem => by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨q, one, part⟩ := sub s mem
      exact ⟨q, List.mem_append_left _ (List.mem_append_left _ one), part⟩
    · exact ⟨s, List.mem_append_left _ (List.mem_append_right _ mem), .refl⟩
  refine leads_go both call (stores.mono fun s mem =>
    List.mem_append_left _ (List.mem_append_left _ mem)) top wide cheap
    fun q g heap top same forward was after still spares out frozen => ?_
  have was' := was.drop_pool
  have out_rs {s x} (mem : s ∈ l) (hit : Hits s x) (off : Outside rs x) :
      Outside (rs ++ hs) x := outside_iff.mpr fun q one other => by
    rcases List.mem_append.mp one with one | one
    · exact outside_iff.mp off q one other
    · exact pool.away q one s mem x other hit
  refine next q g heap top same forward was'.drop_pool after.drop_pool.drop_pool still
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
theorem leads_keep (now : Now G.base S A sp depth w l new k m) (pool : Pool G.base S A sp l hs m)
    (call : Leads G.p G.lib ⟨pc, r, f, m', fs⟩ (Returned G ⟨pc, r, f, m', fs⟩ rs cost out))
    (stores : Changes w m m') (top : r 4 = sp) (sub : Covered rs w) (use : Covered rs l)
    (inner : Covered w l) (cheap : cost ≤ k)
    (next : ∀ q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' → Now G.base S A sp depth w l new (k - cost) heap →
      Still S.I S.start heap →
      Spares l rs m' heap →
      Pool G.base S A sp l hs heap ∧ (∀ s ∈ hs, Same s m heap) ∧ out q heap →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ post :=
  leads_pool now pool call stores top sub use cheap
    fun q g heap top same forward was after still spares out frozen =>
      next q g heap top same forward was after still spares ⟨out.1, fun s mem x hit =>
        (out.2.1 s mem x hit).trans (pool.same inner stores s mem x hit), out.2.2⟩ frozen

/-- Call a function with the given theorem. The pool stays as it is. The
hypothesis `bytes` says that its ranges have the same bytes. -/
elab "xgo_keep " pool:ident spec:term " with " q:ident heap:ident pat:rcasesPat : tactic => do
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
    (conditions ++ [`stores, `top, `sub, `use, `inner, `cheap].filterMap rest.find?)
  setGoals [next]
  clearNamed [`still]
  let id := mkIdent
  evalTactic (← `(tactic|
    (clear $now $pool
     intro $q flags $heap top same forward $(id `was) $(id `now) $(id `still) $(id `spares) out
       frozen
     obtain ⟨$pool, $(id `bytes), out⟩ := out
     replace out := And.intro out True.intro
     try simp only [↓readPut, subLiteral, addLiterals, BitVec.add_assoc, BitVec.add_zero] at top
     try simp only [↓readPut, readKnown, subLiteral, addLiterals, BitVec.add_assoc,
       BitVec.add_zero] at $(id `spares):ident out
     x_transport frozen
     try simp only [↓readPut, readKnown, readMemory]
     obtain ⟨$pat, -⟩ := out
     go_new)))
  setGoals (open_ ++ (← getGoals) ++ others)

end BtcLean.Impl.ISA.X86.Go
