import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet

/-!
  # Paths that meet with a result on x86-64

  Some tests are inlined and take several branches. Their paths meet at one address, and each
  path has set a register to the result. The proof runs each path by hand.

  * `xgo_join pool stop [items] with q heap` splits the proof. The first goal is a run up to
    the address `stop`. The second goal goes on from there. The items list the registers that
    matter there with their values. The pool stays as it is.
  * `xgo_joined pool` ends a path that has no call. The registers must have the values.
  * `xgo_joined_call pool` ends a path behind a call that writes nothing.

  Checked claims:
  * `leads_met_call_keep`: a path behind such a call arrives with the same pool.
-/

namespace BtcLean.Impl.ISA.X86.Go

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Activation Given Now Pool applyWith clearNamed lastFact)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {G : Program} {S : Given} {A : Activation} {sp fs pc x : Word} {depth k : Nat}
  {w l new hs : List (Word × Nat)} {m before start pushed : Memory}
  {r : Nat → Word} {f : Flags} {rest : (Nat → Word) → Prop}

/-- The side that has reached this address behind a call that writes nothing. -/
theorem leads_met_call_keep (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l hs m) (bytes : ∀ s ∈ hs, Same s before m)
    (spares : Spares l [] pushed m) (push : Changes [(sp, 8)] start pushed) (keep : rest r)
    (at_ : pc = x) :
    Leads G.p G.lib ⟨pc, r, f, m, fs⟩
      (Meet G S A sp depth w l new hs k before start x fs rest) :=
  .done ⟨at_, rfl, keep, now, fun s mem y hit off => (spares s mem y hit
    (outside_iff.mpr fun _ no => by cases no)).trans (push y off), pool, bytes⟩

/-- End a path that has no call. -/
macro "xgo_joined " pool:ident : tactic => `(tactic|
  (refine leads_met_keep $(mkIdent `now) $pool ?_ ?_ ?_ rfl
   · region
   · region
   · xgo_values))

/-- End a path behind a call that writes nothing. -/
macro "xgo_joined_call " pool:ident : tactic => `(tactic|
  (refine leads_met_call_keep $(mkIdent `now) $pool $(mkIdent `bytes) $(mkIdent `spares) ?_ ?_ rfl
   · region
   · xgo_values))

/-- Split the proof at the address where the paths meet. -/
elab "xgo_join " pool:ident stop:num " [" items:RV64.Go.meetItem,* "]" " with " q:ident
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
  setGoals (path :: (← getGoals) ++ others)

end BtcLean.Impl.ISA.X86.Go
