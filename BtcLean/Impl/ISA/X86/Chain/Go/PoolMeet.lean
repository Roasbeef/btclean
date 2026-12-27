import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall

/-!
  # Two paths that meet in a function with a pool on x86-64

  The tactic `xgo_meet_keep pool 0xADDR [regs] with q heap` works like
  `xgo_meet`. The rest of the run knows that both paths keep the pool.

  Checked claims:
  * `leads_meet_keep`: the rest of a run after two paths that keep the pool.
  * `leads_met_keep` and `leads_met_scratch_keep`: the ends of the two paths.
-/

namespace BtcLean.Impl.ISA.X86.Go

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go
  (Activation Given Now Pool Scratch applyWith clearNamed lastFact live_same)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {sp pc x fs : Word} {depth k : Nat}
  {w l new hs : List (Word × Nat)} {s : Word × Nat} {m m' before start pushed : Memory}
  {r : Nat → Word} {f : Flags} {post : State → Prop} {rest : (Nat → Word) → Prop}

/-- The state where the paths meet. The memory `start` is that of the branch,
and `m` is the memory behind the last call before it. -/
def Meet (G : Program) (S : Given) (A : Activation) (sp : Word) (depth : Nat)
    (w l new hs : List (Word × Nat)) (k : Nat) (m start : Memory) (at_ fs : Word)
    (rest : (Nat → Word) → Prop) (t : State) : Prop :=
  t.pc = at_ ∧ t.fsBase = fs ∧ rest t.regs ∧ Now G.base S A sp depth w l new k t.mem ∧
    Spares l [(sp, 8)] start t.mem ∧ Pool G.base S A sp l hs t.mem ∧ ∀ s ∈ hs, Same s m t.mem

/-- The two sides of a branch meet at the address `at_`. -/
theorem leads_meet_keep (_now : Now G.base S A sp depth w l new k m)
    (_pool : Pool G.base S A sp l hs m) {at_ : Word}
    (path : Leads G.p G.lib ⟨pc, r, f, m', fs⟩ (Meet G S A sp depth w l new hs k m m' at_ fs rest))
    (next : ∀ q g heap, rest q → Now G.base S A sp depth w l new k heap →
      Still S.I S.start heap → Spares l [(sp, 8)] m' heap → Pool G.base S A sp l hs heap →
      (∀ s ∈ hs, Same s m heap) → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨at_, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ post := by
  refine (path.frozen G.keep).bind fun t both => ?_
  obtain ⟨⟨at_, tls, keep, now, spares, pool, bytes⟩, frozen⟩ := both
  obtain ⟨_, q, g, heap, seg⟩ := t
  change seg = fs at tls
  subst at_ tls
  exact next q g heap keep now now.world.still spares pool bytes frozen

/-- The side that has reached this address without a call. -/
theorem leads_met_keep (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l hs m) (stores : Changes w m m') (inner : Covered w l)
    (keep : rest r) (at_ : pc = x) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ (Meet G S A sp depth w l new hs k m m' x fs rest) :=
  .done ⟨at_, rfl, keep, now.stores stores, fun _ _ _ _ _ => rfl, pool.stores now.able stores,
    pool.same inner stores⟩

/-- The side that has written to a range that nobody relies on. -/
theorem leads_met_scratch_keep (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l hs m) (bytes : ∀ s ∈ hs, Same s before m)
    (spot : Scratch G.base m s) (spares : Spares l [] pushed m)
    (push : Changes [(sp, 8)] start pushed) (stores : Changes [s] m m') (keep : rest r)
    (at_ : pc = x) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩
      (Meet G S A sp depth w l new hs k before start x fs rest) := by
  have after := (now.scratch spot).stores (stores.mono fun _ mem => by
    rw [List.mem_singleton.mp mem]; exact List.mem_cons_self)
  have far {y : Word} (safe : G.heap.Safe sp m y) : m' y = m y :=
    stores y (outside_iff.mpr fun v one other => by
      obtain rfl := List.mem_singleton.mp one
      exact (spot y other).2.2 safe.live)
  refine .done ⟨at_, rfl, keep,
    after.less (fun u mem => ⟨u, List.mem_cons_of_mem _ mem, .refl⟩)
      (fun u mem => ⟨u, mem, .refl⟩) (fun u mem => ⟨u, mem, .refl⟩) le_rfl le_rfl,
    fun u mem y hit off => (far (now.held u mem y hit)).trans
      ((spares u mem y hit (outside_iff.mpr fun _ no => by cases no)).trans (push y off)),
    { pool with held := fun u mem y hit => ?_ },
    fun u mem y hit => (far (pool.held u mem y hit)).trans (bytes u mem y hit)⟩
  have safe := pool.held u mem y hit
  refine ⟨?_, safe.user, safe.high⟩
  rw [live_same (S := S) (w := [s]) (fun v one z hit => ?_) stores]
  · exact safe.live
  · obtain rfl := List.mem_singleton.mp one
    exact ⟨(spot z hit).1, (spot z hit).2.1, fun input => (spot z hit).2.2
      (now.world.live z input)⟩

/-- Run one side of a branch up to the address where the sides meet. Both sides
keep the pool. The claim about the registers is `keep`. -/
partial def runSideKeep (pool : Ident) (stop : Nat) (keep : Expr) : TacticM Unit := do
  let goal ← getMainGoal
  match ← programCounter goal with
  | none =>
    evalTactic (← `(tactic| refine leads_branch (fun _ => ?_) (fun _ => ?_)))
    let sides ← getGoals
    let mut open_ := []
    for side in sides do
      setGoals [side]
      runSideKeep pool stop keep
      open_ := open_ ++ (← getGoals)
    setGoals open_
  | some at_ =>
    if at_ = stop then
      let some now ← lastFact ``Now | throwError "no hypothesis `Now`"
      let owned ← withMainContext do getLocalDeclFromUserName pool.getId
      let given := [(`now, now.toExpr), (`pool, owned.toExpr), (`rest, keep)]
      let rest ← match ← lastFact ``Scratch with
        | none => applyWith goal ``leads_met_keep given []
        | some spot => do
          let some spares ← lastFact ``Spares | throwError "no hypothesis `Spares`"
          let bytes ← withMainContext do getLocalDeclFromUserName `bytes
          applyWith goal ``leads_met_scratch_keep (given ++ [(`spot, spot.toExpr),
            (`spares, spares.toExpr), (`bytes, bytes.toExpr)]) []
      let mut open_ := []
      for (name, goal) in rest do
        setGoals [goal]
        match name with
        | `stores | `push | `inner => evalTactic (← `(tactic| region))
        | `keep => evalTactic (← `(tactic| xgo_values))
        | _ => evalTactic (← `(tactic| rfl))
        open_ := open_ ++ (← getGoals)
      setGoals open_
    else if let some (_, rule) := barrierEntries.find? (·.1 == at_) then
      let some rt ← lastFact ``Runtime | throwError "no hypothesis `Runtime`"
      let entry := mkIdent rule
      let library := mkIdent rt.userName
      evalTactic (← `(tactic|
        (xgo_keep $pool $entry $library _ _ _ _ _ with q heap ⟨kept, own, spot⟩
         have aside := Now.scratch_away $(mkIdent `now) spot)))
      runSideKeep pool stop keep
    else
      let some _ ← runStretch [stop] | throwError "no image has the address {at_}"
      runSideKeep pool stop keep

/-- The two sides of a write barrier meet at the given address. Both keep the
pool. The hypothesis `bytes` says that its ranges have the same bytes. -/
elab "xgo_meet_keep " pool:ident stop:num " [" items:RV64.Go.meetItem,* "]" " with " q:ident
    heap:ident : tactic => do
  let some decl ← lastFact ``Now | throwError "no hypothesis `Now`"
  let owned ← withMainContext do getLocalDeclFromUserName pool.getId
  let goal ← getMainGoal
  let others := (← getGoals).tail
  let some (_, r) ← stateOf goal | throwError "expected a run"
  let word := mkConst ``BtcLean.Impl.Btcd.RiscV.Word
  let keep ← goal.withContext do
    let mut pairs := #[]
    for j in [4, 5, 14, 46, 47] do
      pairs := pairs.push (j, (← registerValue r j).1)
    for item in items.getElems do
      match item with
      | `(RV64.Go.meetItem| $j:num) =>
        pairs := pairs.push (j.getNat, (← registerValue r j.getNat).1)
      | `(RV64.Go.meetItem| $j:num ↦ $v:term) =>
        let v ← Term.elabTermEnsuringType v word
        Term.synthesizeSyntheticMVarsNoPostponing
        pairs := pairs.push (j.getNat, ← instantiateMVars v)
      | _ => throwUnsupportedSyntax
    withLocalDeclD `q (← mkArrow (mkConst ``Nat) word) fun q => do
      let mut claim := mkApp (mkConst ``Forward) q
      for (j, v) in pairs.reverse do
        claim := mkAnd (← mkEq (mkApp q (mkNatLit j)) v) claim
      mkLambdaFVars #[q] claim
  let rest ← applyWith goal ``leads_meet_keep
    [(`_now, decl.toExpr), (`_pool, owned.toExpr), (`at_, mkWord stop.getNat), (`rest, keep)] []
  let some path := rest.find? `path | throwError "no path"
  let some next := rest.find? `next | throwError "no rest"
  setGoals [path]
  runSideKeep pool stop.getNat keep
  let open_ ← getGoals
  setGoals [next]
  let id := mkIdent
  evalTactic (← `(tactic| intro $q flags $heap keep))
  evalTactic (← `(tactic| beta_reduce at keep))
  for _ in [0:items.getElems.size + 5] do
    evalTactic (← `(tactic| obtain ⟨known, keep⟩ := keep))
  evalTactic (← `(tactic| clear $pool))
  clearNamed [`now, `still]
  evalTactic (← `(tactic|
    (intro $(id `now) $(id `still) $(id `spares) $pool $(id `bytes) frozen
     try simp only [subLiteral, addLiterals, BitVec.add_assoc] at $(id `spares):ident
     x_transport frozen)))
  setGoals (open_ ++ (← getGoals) ++ others)

end BtcLean.Impl.ISA.X86.Go
