import BtcLean.Impl.ISA.RV64.Chain.Go.CopyLoop
import BtcLean.Impl.ISA.RV64.Chain.Go.Runtime
import BtcLean.Impl.ISA.RV64.Chain.Go.ZeroLoop

/-!
  # Automatic execution of Go functions on RV64

  These tactics prove theorems of the form

      Ready G S r m rs l depth cost → … →
        Leads G.p G.lib ⟨address, r, m⟩ (Returned G ⟨address, r, m⟩ rs cost out)

  about the linked code. The hypotheses `Linked p images m` name the images
  that a run may enter.

  * `go_start n` opens a frame of `n` bytes.
  * `go_run` executes up to a call, a return or an undecided branch. It
    follows the jumps that the linker inserts between distant functions.
    `go_run j` also stops in front of the offset `j`.
  * `go_call h with q heap out` calls a function with the theorem `h`.
  * `go_meet x [i, …] with q heap` joins the two sides of a write barrier at
    the address `x`. Only the listed registers keep their values.
  * `go_copy` runs a copy loop, and `go_zero` a loop that clears memory.
  * `go_return` closes a return.
  * `go_state` proves `Now` for a theorem about the rest of a function.

  The hypotheses `now`, `still`, `spares` and `skirts` describe the current
  memory. The tactics replace them at each call.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The address and the size of each image that a tactic has seen. -/
initialize imageSizes : IO.Ref (NameMap (Nat × Nat)) ← IO.mkRef {}

/-- The range of an image. -/
unsafe def imageRangeImpl (image : Expr) : MetaM (Option (Nat × Nat)) := do
  let_expr CodeImage.mk base bytes := ← whnfD image | return none
  let some name := bytes.constName? | return none
  if let some range := (← imageSizes.get).find? name then return some range
  let some start ← wordLit? base | return none
  let code ← evalExpr (Array (BitVec 8)) (← inferType bytes) bytes
  let range := (start, code.size)
  imageSizes.modify (·.insert name range)
  return some range

@[implemented_by imageRangeImpl, inherit_doc imageRangeImpl]
opaque imageRange (image : Expr) : MetaM (Option (Nat × Nat))

/-- A proof that the image with this address is loaded, with the range of the
image. -/
def loadedAt (at_ : Nat) : MetaM (Option (Expr × Nat × Nat)) := do
  for decl in (← getLCtx).decls.toList.reduceOption.reverse do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    match_expr type with
    | Loaded _ i _ =>
      if let some (start, size) ← imageRange i then
        if start ≤ at_ && at_ < start + size then return some (decl.toExpr, start, size)
    | Linked family _ images _ =>
      let .const name levels := (← whnfR family) | continue
      let some (.inductInfo info) := (← getEnv).find? name | continue
      for ctor in info.ctors do
        let k := mkConst ctor levels
        if let some (start, size) ← imageRange (mkApp images k) then
          if start ≤ at_ && at_ < start + size then
            return some (mkApp decl.toExpr k, start, size)
    | _ => continue
  return none

/-- The address of the state in a goal about a run. -/
def programCounter (goal : MVarId) : MetaM (Option Nat) := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let_expr Leads _ _ state _ := target | return none
  let_expr BtcLean.Impl.Btcd.RiscV.State.mk pc _ _ := ← whnfR state | return none
  wordLit? pc

/-- Execute one stretch of the image that has the current address. -/
def runStretch (joins : List Nat) : TacticM (Option (Nat × Nat)) := do
  let goal ← getMainGoal
  let some at_ ← programCounter goal | return none
  let some (proof, start, size) ← goal.withContext (loadedAt at_) | return none
  let name := `running
  let next ← goal.withContext do
    let type ← instantiateMVars (← inferType proof)
    (← goal.assert name type proof).intro1P
  let others := (← getGoals).tail
  setGoals [next.2]
  let id := mkIdent name
  let cuts := (joins.filterMap fun j =>
    if start ≤ j && j < start + size then some (Syntax.mkNumLit (toString (j - start)))
    else none).toArray
  evalTactic (← `(tactic| rv_run $id $cuts*))
  let goals ← (← getGoals).mapM fun goal => goal.withContext do
    match (← getLCtx).findFromUserName? name with
    | some decl => goal.tryClear decl.fvarId
    | none => pure goal
  setGoals (goals ++ others)
  return some (start, size)

/-- Execute up to a call, a return, an undecided branch or one of the listed
offsets of the current function. -/
elab "go_run" joins:(ppSpace num)* : tactic => do
  let some at_ ← programCounter (← getMainGoal) | throwError "the address is not a literal"
  let some (_, start, _) ← (← getMainGoal).withContext (loadedAt at_)
    | throwError "no image has the address {at_}"
  let cuts := joins.toList.map fun j => start + j.raw.toNat
  let mut fuel := 200
  while fuel > 0 do
    fuel := fuel - 1
    let some (start, size) ← runStretch cuts | throwError "no image has the current address"
    let some at_ ← programCounter (← getMainGoal) | return
    if cuts.contains at_ then return
    if start < at_ && at_ < start + size then continue
    let some (_, _, size) ← (← getMainGoal).withContext (loadedAt at_) | return
    unless size ≤ 8 do return
  throwError "the run does not end"

/-- The last hypothesis whose type has the given head. -/
def lastFact (head : Name) : TacticM (Option LocalDecl) := withMainContext do
  for decl in (← getLCtx).decls.toList.reduceOption.reverse do
    if decl.isImplementationDetail then continue
    if (← instantiateMVars decl.type).consumeMData.isAppOf head then return some decl
  return none

/-- The ranges that a callee writes meet no other range of the call. -/
macro (name := goSeparateTactic) "go_separate" : tactic => `(tactic|
  ((simp only [Separate, List.cons_append, List.nil_append, List.append_nil, and_true]
    repeat' apply And.intro) <;> region))

/-- Settle a condition of a function theorem at a call. -/
macro (name := goSideTactic) "go_side" : tactic => `(tactic|
  (try simp only [↓readPut, readKnown, subLiteral, addLiterals, BitVec.add_assoc,
      BitVec.add_zero]) <;> first
    | with_reducible assumption
    | go_separate
    | region
    | omega
    | decide
    | with_reducible rfl
    | skip)

/-- Clear the hypotheses with these names. -/
def clearNamed (names : List Name) : TacticM Unit := do
  for name in names do
    let goal ← getMainGoal
    let next ← goal.withContext do
      match (← getLCtx).findFromUserName? name with
      | some decl => goal.tryClear decl.fvarId
      | none => pure goal
    replaceMainGoal [next]

private def nowName : Name := `now
private def wasName : Name := `was
private def stillName : Name := `still
private def sparesName : Name := `spares
private def skirtsName : Name := `skirts
private def awayName : Name := `away
private def readyName : Name := `ready
private def madeName : Name := `made

/-- List the ranges that do not meet for a function that can start. -/
def splitReady (ready : Ident) (type : Expr) : TacticM Unit := do
  let args := type.getAppArgs
  let some rs ← withMainContext (listItems args[4]!) | return
  let some l ← withMainContext (listItems args[5]!) | return
  if rs.isEmpty || rs.length + l.length < 2 then return
  let separate := mkIdent `separate
  let names ← (List.range rs.length).toArray.mapM fun i =>
    `(rcasesPat| $(mkIdent (.mkSimple s!"separate{i}")):ident)
  evalTactic (← `(tactic|
    (have $separate := ($ready).separate
     simp only [Separate, List.cons_append, List.nil_append, List.append_nil, and_true]
       at $separate:ident)))
  if names.size = 1 then return
  evalTactic (← `(tactic| obtain ⟨$[$names],*⟩ := $separate))

/-- Open the frame of a function and pass the check of the stack bound. -/
elab "go_start " n:num : tactic => do
  let some decl ← lastFact ``Ready | throwError "no hypothesis `Ready`"
  let ready := mkIdent decl.userName
  let type := (← instantiateMVars decl.type).consumeMData
  let depth := type.getAppArgs[6]!
  let less ← withMainContext do
    match_expr depth with
    | HAdd.hAdd _ _ _ _ a b =>
      let some k ← getNatValue? b | throwError "unknown stack depth {depth}"
      if k < n.getNat then throwError "the frame does not fit"
      if k = n.getNat then PrettyPrinter.delab a else
        let rest := Syntax.mkNumLit (toString (k - n.getNat))
        `($(← PrettyPrinter.delab a) + $rest)
    | _ => throwError "unknown stack depth {depth}"
  let id := mkIdent
  evalTactic (← `(tactic|
    (have $(id nowName) := Ready.enter $ready (n := $n) (d := $less) (by omega) (by decide) rfl
     have $(id skirtsName) := ($(id nowName)).skirts
     have $(id awayName) := Ready.frame $ready (n := $n) (by omega)
     have $(id stillName) := ($(id nowName)).world.still
     have $(id `guard) := ($(id nowName)).world.guard
     have $(id `guard_in) := ($(id nowName)).world.guard_in
     have $(id `thread) := ($ready).thread
     have $(id `link) := ($ready).link
     have $(id `frame) := Stack.owned ($ready).stack (n := $n) (by omega) (by decide)
     simp only [subLiteral, List.cons_append, List.nil_append] at $(id nowName):ident
     simp only [subLiteral] at $(id skirtsName):ident
     simp only [subLiteral, List.cons_append, List.nil_append] at $(id awayName):ident
     simp only [subLiteral] at $(id `frame):ident
     go_run
     first
       | rw [ite_eq_left (Stack.bound_lt ($ready).stack (by omega))]
       | rw [ite_eq_left (Stack.bound_below ($ready).stack (n := $n - 128) rfl (by omega))])))
  splitReady ready type

/-- Move a new range into the lists of `now`. -/
def growNow (fresh : LocalDecl) : TacticM Unit := withMainContext do
  let args := (← instantiateMVars fresh.type).consumeMData.getAppArgs
  let old := args[3]!
  let some was := (← getLCtx).findFromUserName? wasName | throwError "no state before the call"
  let held := (← instantiateMVars was.type).consumeMData.getAppArgs[6]!
  let facts ← gather
  let some olds ← listRegions old | throwError "unknown storage {old}"
  let some items ← listItems held | throwError "unknown list {held}"
  let mut keep := []
  for s in items.reverse do
    let some region ← region? s | throwError "unknown range {s}"
    let mut clear := true
    for o in olds do
      if (← proveApart facts o region).isNone then clear := false
    if clear then keep := s :: keep
  let pair := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Word) (mkConst ``Nat)
  let list ← Term.exprToSyntax (← mkListLit pair keep)
  let new ← Term.exprToSyntax fresh.toExpr
  let id := mkIdent
  let mut others ← `(others_nil)
  for _ in olds do others ← `(others_cons (by region) $others)
  evalTactic (← `(tactic|
    (have clear := Now.away (l' := $list) $(id wasName) $new (by region) $others
     first
       | replace $(id nowName) := Now.grow $(id wasName) $(id nowName) $new (by region)
       | replace $(id nowName) :=
           Now.join $(id wasName) $(id nowName) $new (by region) (by region))))

/-- A range of a call may come with a fact `Unseen`. Then it meets no range that
the function writes and relies on. -/
def avoidUnseen (held : LocalDecl) : TacticM Unit := withMainContext do
  let range := (← instantiateMVars held.type).consumeMData.appArg!
  let some was := (← getLCtx).findFromUserName? wasName | return
  let args := (← instantiateMVars was.type).consumeMData.getAppArgs
  let some writes ← listItems args[5]! | return
  let some reads ← listItems args[6]! | return
  let keep := writes.filter reads.contains
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    unless type.isAppOfArity ``Unseen 3 && type.appArg! == range do continue
    let pair := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Word) (mkConst ``Nat)
    let list ← Term.exprToSyntax (← mkListLit pair keep)
    let fact ← Term.exprToSyntax decl.toExpr
    evalTactic (← `(tactic|
      have clear := Now.unseen (l' := $list) $(mkIdent wasName) $fact (by region) (by region)))
    return

/-- Move all new ranges into the lists of `now`. A range that is only known to
be `Held` joins the list of ranges that calls leave alone. -/
elab (name := goNewTactic) "go_new" : tactic => do
  let some now ← lastFact ``Now | throwError "no hypothesis `Now`"
  let heap := (← instantiateMVars now.type).consumeMData.appArg!
  let news ← withMainContext do
    (← getLCtx).decls.toList.reduceOption.filterM fun decl => do
      if decl.isImplementationDetail then return false
      let type := (← instantiateMVars decl.type).consumeMData
      return type.isAppOfArity ``Fresh 5 && type.getAppArgs[2]! == heap
  for decl in news do
    let some decl := (← withMainContext getLCtx).find? decl.fvarId | continue
    growNow decl
  let id := mkIdent
  let helds ← withMainContext do
    (← getLCtx).decls.toList.reduceOption.filterM fun decl => do
      if decl.isImplementationDetail then return false
      let type := (← instantiateMVars decl.type).consumeMData
      return type.isAppOfArity ``Held 4 && type.getAppArgs[2]! == heap
  for decl in helds do
    let some decl := (← withMainContext getLCtx).find? decl.fvarId | continue
    withMainContext do avoidUnseen decl
    let held ← withMainContext do Term.exprToSyntax decl.toExpr
    evalTactic (← `(tactic| replace $(id nowName) := Now.hold $(id nowName) $held))
  clearNamed [skirtsName, wasName]
  evalTactic (← `(tactic| have $(id skirtsName) := ($(id nowName)).skirts))

/-- Apply a theorem with values for some of its variables. Only the kernel
checks the values in `late`. The result has the other premises. -/
def applyWith (goal : MVarId) (rule : Name) (given late : List (Name × Expr)) :
    MetaM (NameMap MVarId) := goal.withContext do
  let e ← mkConstWithFreshMVarLevels rule
  let type ← inferType e
  let names ← forallTelescope type fun xs _ => xs.mapM fun x => x.fvarId!.getUserName
  let (args, _, out) ← forallMetaTelescope type
  for (name, value) in given ++ late do
    let some i := names.findIdx? (· == name) | throwError "no variable {name} in {rule}"
    args[i]!.mvarId!.assign value
  for (name, value) in given do
    let some i := names.findIdx? (· == name) | continue
    unless ← isDefEq (← args[i]!.mvarId!.getType) (← inferType value) do
      throwError "wrong type of {name} in {rule}"
  unless ← isDefEq out (← goal.getType) do throwError "{rule} does not fit the goal"
  goal.assign (mkAppN e args)
  let mut rest := {}
  for (name, arg) in names.zip args do
    unless ← arg.mvarId!.isAssigned do rest := rest.insert name arg.mvarId!
  return rest

/-- Settle the conditions of a call. -/
def settleCall (now : Ident) (goals : List MVarId) : TacticM (List MVarId) := do
  let mut open_ := []
  for goal in goals do
    if ← goal.isAssigned then continue
    setGoals [goal]
    let type := (← goal.withContext <| instantiateMVars (← goal.getType)).consumeMData
    if type.isAppOf ``Ready then
      evalTactic (← `(tactic|
        (refine Now.ready $now ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> go_side)))
    else
      evalTactic (← `(tactic| go_side))
    open_ := open_ ++ (← getGoals)
  return open_

/-- Call a function with the given theorem. The names are those of the new
registers, the new memory and the result. Conditions of the theorem that are
not settled come first. -/
elab "go_call " spec:term " with " q:ident heap:ident pat:rcasesPat : tactic => do
  let some decl ← lastFact ``Now | throwError "no hypothesis `Now`"
  let others := (← getGoals).tail
  let now := mkIdent decl.userName
  let rest ← applyWith (← getMainGoal) ``leads_go [(`now, decl.toExpr)] []
  let some call := rest.find? `call | throwError "no call"
  let some next := rest.find? `next | throwError "no rest"
  setGoals [call]
  evalTactic (← `(tactic| apply $spec))
  let conditions ← getGoals
  let open_ ← settleCall now
    (conditions ++ [`stores, `top, `thread, `sub, `cheap].filterMap rest.find?)
  setGoals [next]
  clearNamed [stillName]
  let id := mkIdent
  evalTactic (← `(tactic|
    (clear $now
     intro $q $heap top thread $(id wasName) $(id nowName) $(id stillName) $(id sparesName) out
       frozen
     replace out := And.intro out True.intro
     try simp only [↓readPut, readKnown, subLiteral, addLiterals, BitVec.add_assoc,
       BitVec.add_zero] at $(id sparesName):ident out
     rv_transport frozen
     simp only [↓readPut, readKnown]
     obtain ⟨$pat, -⟩ := out
     go_new)))
  setGoals (open_ ++ (← getGoals) ++ others)

/-- Prove `Now` for the current memory with shorter lists. This passes the state
to a theorem about the rest of the function. -/
macro (name := goStateTactic) "go_state" : tactic => `(tactic|
  (refine Now.less (Now.stores (by with_reducible assumption) ?_) ?_ ?_ ?_ le_rfl (by omega) <;>
    region))

/-- The registers of a copy loop: source, target, end and the byte. -/
def copyRegisters : Stretch → Option (Nat × Nat × Nat × Nat)
  | .next (.base (.lb t a _)) _ tail =>
    let rec
      /-- The first register of the branch at the end of the loop. -/
      last : Stretch → Option Nat
      | .next _ _ tail => last tail
      | .last (.base (.bne e _ _)) _ => some e
      | .last _ _ => none
    match tail with
    | .next (.base (.sb b _ _)) _ _ => (last tail).map fun e => (a, b, e, t)
    | _ => none
  | _ => none

/-- Read the code of a loaded image. -/
unsafe def imageCodeImpl (image : Expr) : MetaM (Array (BitVec 8)) := do
  let_expr CodeImage.mk _ bytes := ← whnfD image | throwError "unknown image {image}"
  evalExpr (Array (BitVec 8)) (← inferType bytes) bytes

@[implemented_by imageCodeImpl, inherit_doc imageCodeImpl]
opaque imageCode (image : Expr) : MetaM (Array (BitVec 8))

/-- Run a copy loop. The name is that of the new memory. The hypotheses
`copy` and `changes` describe it. -/
elab "go_copy " heap:ident : tactic => do
  let goal ← getMainGoal
  let some at_ ← programCounter goal | throwError "the address is not a literal"
  let rest ← goal.withContext do
    let some (proof, start, _) ← loadedAt at_ | throwError "no image has the address {at_}"
    let type ← whnfR (← instantiateMVars (← inferType proof))
    let_expr Loaded _ i _ := type | throwError "expected a loaded function"
    let code ← imageCode i
    let off := at_ - start
    let some block := stretch code [] off code.size | throwError "no complete stretch"
    let some (a, b, e, t) := copyRegisters block | throwError "this is no copy loop"
    unless toExpr block == toExpr (copyRound a b e t) do throwError "this is no copy loop"
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    let_expr Leads _ _ state _ := target | throwError "expected a run"
    let_expr BtcLean.Impl.Btcd.RiscV.State.mk _ r _ := ← whnfR state
      | throwError "unknown state"
    let value (j : Nat) : MetaM (Expr × Expr) := do
      let (v, h?) ← registerValue r j
      return (v, h?.getD (← mkEqRefl v))
    let (src, at_a) ← value a
    let (dst, at_b) ← value b
    let (stop, _) ← value e
    let (one, two) := (← splitAddress src, ← splitAddress stop)
    let (some o, some o') := (one.lit, two.lit) | throwError "unknown length"
    let n := (o' + 2 ^ 64 - o) % 2 ^ 64
    let lit := mkNatLit
    let word := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let optional := mkApp (mkConst ``Option [0]) (mkConst ``Stretch)
    let found := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Stretch) (toExpr block)
    applyWith goal ``leads_copyLoop [(`a, lit a), (`b, lit b), (`e, lit e), (`t, lit t),
      (`code, proof), (`off, lit off), (`fuel, lit code.size), (`k, lit (n / 8 - 1)), (`n, lit n),
      (`src, src), (`dst, dst), (`at_a, at_a), (`at_b, at_b)]
      [(`decoded, mkApp2 (mkConst ``Eq.refl [1]) optional found),
      (`even, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)),
      (`at_, mkApp2 (mkConst ``Eq.refl [1]) word (mkWord at_))]
  let others := (← getGoals).tail
  let mut open_ := []
  for name in [`names, `count, `at_e, `read, `write, `apart] do
    let some goal := rest.find? name | continue
    setGoals [goal]
    evalTactic (← `(tactic| first | decide | go_side))
    open_ := open_ ++ (← getGoals)
  let some next := rest.find? `next | throwError "no rest"
  setGoals [next]
  let id := mkIdent
  evalTactic (← `(tactic|
    (intro byte $heap $(id `copy) $(id `changes) frozen
     rv_transport frozen
     simp only [addLiterals, BitVec.add_assoc, BitVec.add_zero, BitVec.zero_add, sortPut])))
  setGoals (open_ ++ (← getGoals) ++ others)

/-- The registers of a loop that clears memory: target and end. -/
def zeroRegisters : Stretch → Option (Nat × Nat)
  | .next (.base (.sb a _ _)) _ tail =>
    let rec
      /-- The first register of the branch at the end of the loop. -/
      last : Stretch → Option Nat
      | .next _ _ tail => last tail
      | .last (.base (.bne e _ _)) _ => some e
      | .last _ _ => none
    (last tail).map fun e => (a, e)
  | _ => none

/-- Run a loop that clears memory. The name is that of the new memory. The
hypotheses `zeros` and `changes` describe it. -/
elab "go_zero " heap:ident : tactic => do
  let goal ← getMainGoal
  let some at_ ← programCounter goal | throwError "the address is not a literal"
  let rest ← goal.withContext do
    let some (proof, start, _) ← loadedAt at_ | throwError "no image has the address {at_}"
    let type ← whnfR (← instantiateMVars (← inferType proof))
    let_expr Loaded _ i _ := type | throwError "expected a loaded function"
    let code ← imageCode i
    let off := at_ - start
    let some block := stretch code [] off code.size | throwError "no complete stretch"
    let some (a, e) := zeroRegisters block | throwError "this loop does not clear memory"
    unless toExpr block == toExpr (zeroRound a e) do throwError "this loop does not clear memory"
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    let_expr Leads _ _ state _ := target | throwError "expected a run"
    let_expr BtcLean.Impl.Btcd.RiscV.State.mk _ r _ := ← whnfR state
      | throwError "unknown state"
    let (dst, h?) ← registerValue r a
    let at_a := h?.getD (← mkEqRefl dst)
    let (stop, _) ← registerValue r e
    let (one, two) := (← splitAddress dst, ← splitAddress stop)
    let (some o, some o') := (one.lit, two.lit) | throwError "unknown length"
    let n := (o' + 2 ^ 64 - o) % 2 ^ 64
    let lit := mkNatLit
    let word := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let optional := mkApp (mkConst ``Option [0]) (mkConst ``Stretch)
    let found := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Stretch) (toExpr block)
    applyWith goal ``leads_zeroLoop [(`a, lit a), (`e, lit e), (`code, proof), (`off, lit off),
      (`fuel, lit code.size), (`k, lit (n / 8 - 1)), (`n, lit n), (`dst, dst), (`at_a, at_a)]
      [(`decoded, mkApp2 (mkConst ``Eq.refl [1]) optional found),
      (`even, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)),
      (`at_, mkApp2 (mkConst ``Eq.refl [1]) word (mkWord at_))]
  let others := (← getGoals).tail
  let mut open_ := []
  for name in [`names, `count, `at_e, `write] do
    let some goal := rest.find? name | continue
    setGoals [goal]
    evalTactic (← `(tactic| first | decide | go_side))
    open_ := open_ ++ (← getGoals)
  let some next := rest.find? `next | throwError "no rest"
  setGoals [next]
  let id := mkIdent
  evalTactic (← `(tactic|
    (intro $heap $(id `zeros) $(id `changes) frozen
     rv_transport frozen
     simp only [addLiterals, BitVec.add_assoc, BitVec.add_zero, BitVec.zero_add, sortPut])))
  setGoals (open_ ++ (← getGoals) ++ others)

/-- Close a return. The hypothesis `made` lists the new ranges. What remains
is the claim about the result. -/
elab (name := goReturnTactic) "go_return" : tactic => do
  let id := mkIdent
  evalTactic (← `(tactic|
    (refine Now.back $(id nowName) (by region) (by with_reducible assumption) rfl
       (by simp only [↓readPut, readKnown]) (by simp only [↓readPut, readKnown]) ?_
     intro $(id madeName):ident
     try simp only [↓readPut, readKnown])))

/-- A register that keeps its value where two paths meet. -/
syntax meetItem := num (" ↦ " term)?

/-- The entries of the buffer of the write barrier. -/
def barrierEntries : List (Nat × Name) :=
  [(0x81b30, ``Runtime.barrier1), (0x81b40, ``Runtime.barrier2), (0x81b50, ``Runtime.barrier3),
    (0x81b60, ``Runtime.barrier4), (0x81b70, ``Runtime.barrier5)]

/-- Prove that the listed registers have their values where the paths meet. -/
macro (name := goValuesTactic) "go_values" : tactic => `(tactic|
  (beta_reduce
   repeat' apply And.intro
   all_goals first
     | exact True.intro
     | (simp only [↓readPut, readKnown, readMemory]; done)
     | with_reducible rfl))

/-- Run one side of a branch up to the address where the sides meet. The claim
about the registers is `keep`. -/
partial def runSide (stop : Nat) (keep : Expr) : TacticM Unit := do
  let goal ← getMainGoal
  match ← programCounter goal with
  | none =>
    evalTactic (← `(tactic| refine leads_branch (fun _ => ?_) (fun _ => ?_)))
    let sides ← getGoals
    let mut open_ := []
    for side in sides do
      setGoals [side]
      runSide stop keep
      open_ := open_ ++ (← getGoals)
    setGoals open_
  | some at_ =>
    if at_ = stop then
      let some now ← lastFact ``Now | throwError "no hypothesis `Now`"
      let spot ← lastFact ``Scratch
      let rest ← match spot with
        | none => applyWith goal ``Now.met [(`now, now.toExpr), (`rest, keep)] []
        | some spot => do
          let some spares ← lastFact ``Spares | throwError "no hypothesis `Spares`"
          applyWith goal ``Now.met_scratch [(`now, now.toExpr), (`rest, keep),
            (`spot, spot.toExpr), (`spares, spares.toExpr)] []
      let mut open_ := []
      for (name, goal) in rest do
        setGoals [goal]
        match name with
        | `stores => evalTactic (← `(tactic| region))
        | `keep => evalTactic (← `(tactic| go_values))
        | _ => evalTactic (← `(tactic| rfl))
        open_ := open_ ++ (← getGoals)
      setGoals open_
    else if let some (_, rule) := barrierEntries.find? (·.1 == at_) then
      let some rt ← lastFact ``Runtime | throwError "no hypothesis `Runtime`"
      let entry := mkIdent rule
      let library := mkIdent rt.userName
      evalTactic (← `(tactic|
        (go_call $entry $library _ _ _ with q heap ⟨kept, own, spot⟩
         have aside := Now.scratch_away $(mkIdent nowName) spot)))
      runSide stop keep
    else
      let some _ ← runStretch [stop] | throwError "no image has the address {at_}"
      runSide stop keep

/-- The two sides of a write barrier meet at the given address. The rest of
the run knows the listed registers and the ranges that calls leave alone. An
entry `i ↦ v` also names the value of the register. -/
elab "go_meet " stop:num " [" items:meetItem,* "]" " with " q:ident heap:ident : tactic => do
  let some decl ← lastFact ``Now | throwError "no hypothesis `Now`"
  let goal ← getMainGoal
  let others := (← getGoals).tail
  let keep ← goal.withContext do
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    let_expr Leads _ _ state _ := target | throwError "expected a run"
    let_expr BtcLean.Impl.Btcd.RiscV.State.mk _ r _ := ← whnfR state
      | throwError "unknown state"
    let mut pairs := #[]
    for j in [2, 27] do
      pairs := pairs.push (j, (← registerValue r j).1)
    for item in items.getElems do
      match item with
      | `(meetItem| $j:num) => pairs := pairs.push (j.getNat, (← registerValue r j.getNat).1)
      | `(meetItem| $j:num ↦ $v:term) =>
        let v ← Term.elabTermEnsuringType v (mkConst ``Word)
        Term.synthesizeSyntheticMVarsNoPostponing
        pairs := pairs.push (j.getNat, ← instantiateMVars v)
      | _ => throwUnsupportedSyntax
    withLocalDeclD `q (← mkArrow (mkConst ``Nat) (mkConst ``Word)) fun q => do
      let mut claim := mkConst ``True
      for (j, v) in pairs.reverse do
        claim := mkAnd (← mkEq (mkApp q (mkNatLit j)) v) claim
      mkLambdaFVars #[q] claim
  let rest ← applyWith goal ``leads_meet
    [(`_now, decl.toExpr), (`at_, mkWord stop.getNat), (`rest, keep)] []
  let some path := rest.find? `path | throwError "no path"
  let some next := rest.find? `next | throwError "no rest"
  setGoals [path]
  runSide stop.getNat keep
  let open_ ← getGoals
  setGoals [next]
  let id := mkIdent
  evalTactic (← `(tactic| intro $q $heap keep))
  evalTactic (← `(tactic| beta_reduce at keep))
  for _ in [0:items.getElems.size + 2] do
    evalTactic (← `(tactic| obtain ⟨known, keep⟩ := keep))
  evalTactic (← `(tactic| clear keep))
  clearNamed [nowName, stillName]
  evalTactic (← `(tactic|
    (intro $(id nowName) $(id stillName) $(id sparesName) frozen
     rv_transport frozen)))
  setGoals (open_ ++ (← getGoals) ++ others)

end BtcLean.Impl.ISA.RV64.Go
