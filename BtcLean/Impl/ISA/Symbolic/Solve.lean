import BtcLean.Impl.ISA.Symbolic.Spares

/-!
  # Finding the region facts for an address

  The search uses the hypotheses of the goal: the regions with their
  permissions, the pairs of regions that do not overlap and the changes made
  by calls. Every result is a proof term for the kernel. A failed search
  leaves the goal as it is.
-/

namespace BtcLean.Impl.ISA.Symbolic

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span DataAccess)

/-- The value of a literal machine word. It also evaluates sums, differences
and definitions of literals. -/
partial def wordLit? (e : Expr) : MetaM (Option Nat) := do
  let e := e.consumeMData
  match_expr e with
  | BitVec.ofNat n v =>
    let some 64 ← getNatValue? n | return none
    return (← getNatValue? v).map (· % 2 ^ 64)
  | OfNat.ofNat t v _ =>
    let some v := v.rawNatLit? | return none
    if (← whnfR t).isAppOfArity ``BitVec 1 then return some (v % 2 ^ 64) else return none
  | Neg.neg _ _ v => return (← wordLit? v).map fun v => (2 ^ 64 - v) % 2 ^ 64
  | HAdd.hAdd _ _ _ _ a b =>
    let some a ← wordLit? a | return none
    return (← wordLit? b).map fun b => (a + b) % 2 ^ 64
  | HSub.hSub _ _ _ _ a b =>
    let some a ← wordLit? a | return none
    return (← wordLit? b).map fun b => (a + 2 ^ 64 - b) % 2 ^ 64
  | _ =>
    if e.isConst then
      if let some v ← delta? e then return ← wordLit? v
    return none

/-- A literal machine word. -/
def mkWord (v : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit v)

/-- An address with its base and its distance from it. -/
structure Address where
  /-- The base. -/
  base : Expr
  /-- The distance. -/
  off : Expr
  /-- The distance as a number if it is a literal. -/
  lit : Option Nat
  /-- The address. -/
  whole : Expr
  /-- `At base off whole`. -/
  proof : Expr

private def wordType : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)

private theorem At.more {x o b c o' : Word} (h : At x o b) (e : o + c = o') : At x o' (b + c) := by
  rw [show b = x + o from h, ← e]
  exact BitVec.add_assoc x o c

private theorem At.less {x o b c o' : Word} (h : At x o b) (e : o - c = o') : At x o' (b - c) := by
  rw [show b = x + o from h, ← e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  omega

/-- Split an address into a base and a distance. -/
partial def splitAddress (a : Expr) : MetaM Address := do
  let a := a.consumeMData
  let atom : Address := {
    base := a, off := mkWord 0, lit := some 0, whole := a, proof := mkApp (mkConst ``At.base) a }
  if let some v ← wordLit? a then
    return { base := mkWord 0, off := a, lit := some v, whole := a,
             proof := mkApp (mkConst ``At.lit) a }
  match_expr a with
  | HAdd.hAdd _ _ _ _ b c =>
    let s ← splitAddress b
    match s.lit, ← wordLit? c with
    | some 0, lit =>
      if s.whole == s.base then
        return { base := b, off := c, lit, whole := a, proof := mkApp2 (mkConst ``At.add) b c }
      let off := match lit with | some l => mkWord l | none => c
      match lit with
      | some _ =>
        return { base := s.base, off, lit, whole := a,
                 proof := mkAppN (mkConst ``At.more) #[s.base, s.off, b, c, off, s.proof,
                   mkApp2 (mkConst ``Eq.refl [1]) wordType off] }
      | none =>
        let off ← mkAppM ``HAdd.hAdd #[s.off, c]
        return { base := s.base, off, lit := none, whole := a,
                 proof := mkAppN (mkConst ``At.more) #[s.base, s.off, b, c, off, s.proof,
                   mkApp2 (mkConst ``Eq.refl [1]) wordType off] }
    | some l, some k =>
      let v := (l + k) % 2 ^ 64
      let off := mkWord v
      return { base := s.base, off, lit := some v, whole := a,
               proof := mkAppN (mkConst ``At.more) #[s.base, s.off, b, c, off, s.proof,
                 mkApp2 (mkConst ``Eq.refl [1]) wordType off] }
    | _, _ =>
      let off ← mkAppM ``HAdd.hAdd #[s.off, c]
      return { base := s.base, off, lit := none, whole := a,
               proof := mkAppN (mkConst ``At.more) #[s.base, s.off, b, c, off, s.proof,
                 mkApp2 (mkConst ``Eq.refl [1]) wordType off] }
  | HSub.hSub _ _ _ _ b c =>
    let s ← splitAddress b
    match s.lit, ← wordLit? c with
    | some l, some k =>
      let v := (l + 2 ^ 64 - k) % 2 ^ 64
      let off := mkWord v
      return { base := s.base, off, lit := some v, whole := a,
               proof := mkAppN (mkConst ``At.less) #[s.base, s.off, b, c, off, s.proof,
                 mkApp2 (mkConst ``Eq.refl [1]) wordType off] }
    | _, _ => return atom
  | _ => return atom

/-- A region given by its start and its size. -/
structure Region where
  /-- The start. -/
  start : Address
  /-- The size. -/
  size : Expr
  /-- The size as a number if it is a literal. -/
  lit : Option Nat
  /-- The pair. -/
  whole : Expr

/-- Read a pair of a start and a size. -/
def region? (r : Expr) : MetaM (Option Region) := do
  let r := r.consumeMData
  match_expr r with
  | Prod.mk _ _ a n => return some ⟨← splitAddress a, n, ← getNatValue? n, r⟩
  | _ =>
    let w ← whnfR r
    match_expr w with
    | Prod.mk _ _ a n => return some ⟨← splitAddress a, n, ← getNatValue? n, r⟩
    | _ => return none

/-- The region of an access. -/
def regionAt (a n : Expr) : MetaM Region := do
  return ⟨← splitAddress a, n, ← getNatValue? n,
    mkApp4 (mkConst ``Prod.mk [0, 0]) wordType (mkConst ``Nat) a n⟩

private def truth : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Prove a condition on symbolic distances by arithmetic. -/
syntax "region_side" : tactic

macro_rules
  | `(tactic| region_side) => `(tactic| first | with_reducible assumption | omega | bv_omega)

/-- Hypotheses that say nothing about sizes: values of registers and of memory. The arithmetic
tactic would turn each of them into equations modulo `2 ^ 64`. -/
private def values : MetaM (Array FVarId) := do
  let mut found := #[]
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    let type := (← instantiateMVars decl.type).consumeMData
    if type.isForall then
      if ← isProp type then found := found.push decl.fvarId
    else if let some (kind, _, _) := type.eq? then
      if (← whnfR kind).isAppOf ``BitVec then found := found.push decl.fvarId
  return found

/-- Run the arithmetic tactic on a condition. -/
def side (type : Expr) : MetaM (Option Expr) := do
  let goal ← mkFreshExprMVar type
  try
    let code ← `(tactic| (first | region_side | fail))
    let (rest, _) ← Lean.Elab.runTactic (← goal.mvarId!.tryClearMany (← values)) code
    let proof ← instantiateMVars goal
    if rest.isEmpty && !proof.hasSorry then return some proof else return none
  catch _ => return none

private def sameBase (a b : Address) : MetaM Bool := do
  if a.base == b.base then return true
  if a.base.isFVar && b.base.isFVar then return false
  withNewMCtxDepth <| withReducible <| isDefEq a.base b.base

private def dist (a b : Nat) : Nat := (a + 2 ^ 64 - b) % 2 ^ 64

private def distExpr (o o' : Expr) : MetaM Expr := do
  return mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) (← mkAppM ``HSub.hSub #[o, o'])

private def leExpr (a b : Expr) : Expr :=
  mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) a b

/-- `Part r s` for two ranges around one base. -/
def partDirect (r s : Region) : MetaM (Option Expr) := do
  unless ← sameBase r.start s.start do return none
  let x := r.start.base
  let args := #[x, r.start.off, s.start.off, r.start.whole, s.start.whole, r.size, s.size]
  if let (some o, some o', some n, some k) := (r.start.lit, s.start.lit, r.lit, s.lit) then
    if dist o o' + n ≤ k then
      return mkAppN (mkConst ``part_at) (args ++ #[r.start.proof, s.start.proof, truth])
    return none
  let goal := leExpr (← mkAppM ``HAdd.hAdd #[← distExpr r.start.off s.start.off, r.size]) s.size
  let some h ← side goal | return none
  return mkAppN (mkConst ``part_of) (args ++ #[r.start.proof, s.start.proof, h])

/-- `Apart r s` for two ranges around one base. -/
def apartDirect (r s : Region) : MetaM (Option Expr) := do
  unless ← sameBase r.start s.start do return none
  let x := r.start.base
  let args := #[x, r.start.off, s.start.off, r.start.whole, s.start.whole, r.size, s.size]
  if let (some o, some o', some n, some k) := (r.start.lit, s.start.lit, r.lit, s.lit) then
    if n ≤ dist o' o && k ≤ dist o o' then
      return mkAppN (mkConst ``apart_at) (args ++ #[r.start.proof, s.start.proof, truth])
    return none
  let some one ← side (leExpr r.size (← distExpr s.start.off r.start.off)) | return none
  let some two ← side (leExpr s.size (← distExpr r.start.off s.start.off)) | return none
  return mkAppN (mkConst ``apart_of) (args ++ #[r.start.proof, s.start.proof, one, two])

/-- The hypotheses about memory. -/
structure Facts where
  /-- Two apart regions with the proof. -/
  aparts : Array (Region × Region × Expr) := #[]
  /-- Lists of apart regions with the list and the proof. -/
  lists : Array (Array Region × Expr × Expr) := #[]
  /-- Readable regions: the permission, the alignment and proofs of both. -/
  shown : Array (Expr × Expr × Region × Expr) := #[]
  /-- Regions with both permissions. -/
  owned : Array (Expr × Expr × Expr × Region × Expr) := #[]
  /-- Regions that are never written. -/
  fixed : Array (Expr × Region × Expr) := #[]
  /-- Changes: the list, the old and the new memory. -/
  changes : Array (Expr × Expr × Expr × Expr) := #[]
  /-- Copies: the old and the new memory, the destination, the source and the size. -/
  copies : Array (Expr × Expr × Region × Expr × Expr) := #[]
  /-- Cleared ranges. -/
  zeros : Array (Expr × Region × Expr) := #[]
  /-- Equations about reads: the memory, the address, the size and the value. -/
  values : Array (Expr × Address × Expr × Expr × Expr) := #[]
  /-- Kept ranges: the list, the changed ranges, the old and the new memory. -/
  spares : Array (Array Region × Expr × Expr × Expr × Expr × Expr) := #[]
  /-- Addresses with their first values: the set, the first memory and the memory. -/
  stills : Array (Expr × Expr × Expr × Expr) := #[]
  /-- Regions inside a set of addresses. -/
  withins : Array (Expr × Region × Expr) := #[]
  /-- A region that avoids a list of regions. -/
  aways : Array (Region × Array Region × Expr × Expr) := #[]
  /-- Lists of regions that avoid a set of addresses. -/
  skirts : Array (Expr × Array Region × Expr × Expr) := #[]

/-- The entries of a literal list. -/
partial def listItems (l : Expr) : MetaM (Option (List Expr)) := do
  let l := l.consumeMData
  match_expr l with
  | List.nil _ => return some []
  | List.cons _ a t => return (← listItems t).map (a :: ·)
  | _ =>
    let w ← whnfR l
    if w == l then return none else listItems w

/-- The regions of a literal list. -/
def listRegions (l : Expr) : MetaM (Option (Array Region)) := do
  let some items ← listItems l | return none
  let mut regions := #[]
  for r in items do
    let some r ← region? r | return none
    regions := regions.push r
  return some regions

/-- Collect the hypotheses about memory. -/
def gather : MetaM Facts := do
  let mut facts : Facts := {}
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    let proof := decl.toExpr
    match_expr type with
    | Apart r s =>
      if let (some r, some s) := (← region? r, ← region? s) then
        facts := { facts with aparts := facts.aparts.push (r, s, proof) }
    | List.Pairwise _ rel l =>
      if rel.isConstOf ``Apart then
        if let some items ← listItems l then
          let mut regions := #[]
          for r in items do
            if let some r ← region? r then regions := regions.push r
          if regions.size = items.length then
            facts := { facts with lists := facts.lists.push (regions, l, proof) }
    | Shown read al r =>
      if let some r ← region? r then
        facts := { facts with shown := facts.shown.push (read, al, r, proof) }
    | Owned read write al r =>
      if let some r ← region? r then
        facts := { facts with
          shown := facts.shown.push (read, al, r,
            mkAppN (mkConst ``Owned.toShown) #[read, write, al, r.whole, proof])
          owned := facts.owned.push (read, write, al, r, proof) }
    | Fixed write r =>
      if let some r ← region? r then
        facts := { facts with fixed := facts.fixed.push (write, r, proof) }
    | Changes rs m heap =>
      facts := { facts with changes := facts.changes.push (rs, m, heap, proof) }
    | Copy m heap dst src n =>
      facts := { facts with copies := facts.copies.push (m, heap, ← regionAt dst n, src, proof) }
    | Zeros heap dst n =>
      facts := { facts with zeros := facts.zeros.push (heap, ← regionAt dst n, proof) }
    | Eq _ a b =>
      let_expr readLE m a n := a | continue
      facts := { facts with values := facts.values.push (m, ← splitAddress a, n, b, proof) }
    | Spares l rs m heap =>
      if let some regions ← listRegions l then
        facts := { facts with spares := facts.spares.push (regions, l, rs, m, heap, proof) }
    | Still set start m =>
      facts := { facts with stills := facts.stills.push (set, start, m, proof) }
    | Within set r =>
      if let some r ← region? r then
        facts := { facts with withins := facts.withins.push (set, r, proof) }
    | Away r l =>
      if let (some r, some regions) := (← region? r, ← listRegions l) then
        facts := { facts with aways := facts.aways.push (r, regions, l, proof) }
    | Skirts set l =>
      if let some regions ← listRegions l then
        facts := { facts with skirts := facts.skirts.push (set, regions, l, proof) }
    | _ => pure ()
  return facts

/-- `Part r s`. -/
def provePart (r s : Region) : MetaM (Option Expr) := do
  if r.whole == s.whole then return some (mkApp (mkConst ``Part.refl) r.whole)
  partDirect r s

/-- The entry `i` of a literal list is `r`. -/
private def entryProof (r : Expr) : Expr :=
  let t := mkApp2 (mkConst ``Prod [0, 0]) wordType (mkConst ``Nat)
  mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) t)
    (mkApp2 (mkConst ``Option.some [0]) t r)

/-- The first region of a list that contains `r`. -/
def findPart (r : Region) (l : Array Region) : MetaM (Option (Nat × Region × Expr)) := do
  for h : i in [0:l.size] do
    if let some part ← provePart r l[i] then return some (i, l[i], part)
  return none

private def spanWrite (o : Expr × Expr × Expr × Region × Expr) : Expr :=
  mkAppN (mkConst ``Owned.write) #[o.1, o.2.1, o.2.2.1, o.2.2.2.1.whole, o.2.2.2.2]

/-- `Apart r s`. -/
def proveApart (facts : Facts) (r s : Region) : MetaM (Option Expr) := do
  if let some h ← apartDirect r s then return some h
  let viaPair (u v : Region) (h : Expr) : MetaM (Option Expr) := do
    if let some one ← provePart r u then
      if let some two ← provePart s v then
        return some (mkAppN (mkConst ``apart_parts)
          #[r.whole, s.whole, u.whole, v.whole, h, one, two])
    if let some one ← provePart r v then
      if let some two ← provePart s u then
        return some (mkAppN (mkConst ``apart_parts')
          #[r.whole, s.whole, u.whole, v.whole, h, one, two])
    return none
  for (u, v, h) in facts.aparts do
    if let some h ← viaPair u v h then return some h
  for (l, list, h) in facts.lists do
    let mut one := none
    let mut two := none
    for hi : i in [0:l.size] do
      if one.isNone then if let some p ← provePart r l[i] then one := some (i, p)
      if two.isNone then if let some p ← provePart s l[i] then two := some (i, p)
    if let (some (i, p), some (j, q)) := (one, two) then
      if i ≠ j then
        let (a, b) := if i < j then (i, j) else (j, i)
        let some u := l[a]? | continue
        let some v := l[b]? | continue
        let entry (u : Expr) : Expr :=
          let t := mkApp2 (mkConst ``Prod [0, 0]) wordType (mkConst ``Nat)
          mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) t)
            (mkApp2 (mkConst ``Option.some [0]) t u)
        let pick := mkAppN (mkConst ``apart_pick) #[u.whole, v.whole, list, h, mkNatLit a,
          mkNatLit b, truth, entry u.whole, entry v.whole]
        let rule := if i < j then ``apart_parts else ``apart_parts'
        return some (mkAppN (mkConst rule) #[r.whole, s.whole, u.whole, v.whole, pick, p, q])
  for (write, v, h) in facts.fixed do
    let meets (r s : Region) : MetaM (Option Expr) := do
      let some two ← provePart s v | return none
      for o in facts.owned do
        unless o.2.1 == write do continue
        if let some one ← provePart r o.2.2.2.1 then
          return some (mkAppN (mkConst ``apart_fixed)
            #[r.whole, s.whole, o.2.2.2.1.whole, v.whole, write, h, spanWrite o, one, two])
      return none
    if let some h ← meets r s then return some h
    if let some h ← meets s r then
      return some (mkApp3 (mkConst ``Apart.symm) s.whole r.whole h)
  for (u, l, list, h) in facts.aways do
    let avoids (r s : Region) : MetaM (Option Expr) := do
      let some one ← provePart r u | return none
      let some (i, v, two) ← findPart s l | return none
      return some (mkAppN (mkConst ``away_pick)
        #[list, r.whole, v.whole, u.whole, h, mkNatLit i, entryProof v.whole, one, s.whole, two])
    if let some h ← avoids r s then return some h
    if let some h ← avoids s r then
      return some (mkApp3 (mkConst ``Apart.symm) s.whole r.whole h)
  for (set, l, list, h) in facts.skirts do
    let avoids (r s : Region) : MetaM (Option Expr) := do
      for (set', v, own) in facts.withins do
        unless set' == set do continue
        let some two ← provePart s v | continue
        let some (i, u, one) ← findPart r l | return none
        return some (mkAppN (mkConst ``skirts_pick) #[set, list, r.whole, u.whole, v.whole, h, own,
          mkNatLit i, entryProof u.whole, one, s.whole, two])
      return none
    if let some h ← avoids r s then return some h
    if let some h ← avoids s r then
      return some (mkApp3 (mkConst ``Apart.symm) s.whole r.whole h)
  return none

/-- `Clear rs a n`. -/
def proveClear (facts : Facts) (rs a n : Expr) : MetaM (Option Expr) := do
  let some items ← listItems rs | return none
  let target ← regionAt a n
  let pair := mkApp2 (mkConst ``Prod [0, 0]) wordType (mkConst ``Nat)
  let mut proof := mkApp2 (mkConst ``clear_nil) a n
  let mut rest := mkApp (mkConst ``List.nil [0]) pair
  for r in items.reverse do
    let some region ← region? r | return none
    let some h ← proveApart facts region target | return none
    proof := mkAppN (mkConst ``clear_cons) #[a, n, r, rest, h, proof]
    rest := mkApp3 (mkConst ``List.cons [0]) pair r rest
  return some proof

/-- One range inside another: whether the distances are literals, and the proof
of the matching condition. -/
def insideProof (r s : Region) : MetaM (Option (Bool × Expr)) := do
  unless ← sameBase r.start s.start do return none
  if let (some o, some o', some n, some k) := (r.start.lit, s.start.lit, r.lit, s.lit) then
    if dist o o' + n ≤ k then return some (true, truth) else return none
  let goal := leExpr (← mkAppM ``HAdd.hAdd #[← distExpr r.start.off s.start.off, r.size]) s.size
  return (← side goal).map (false, ·)

/-- The byte load behind a value that was stored as one byte. -/
private def byteSource? (v : Expr) : Option (Expr × Expr × Option Expr) :=
  let load (v : Expr) : Option (Expr × Expr) :=
    match_expr v with
    | readLE m b k => if k == mkNatLit 1 || k.nat? == some 1 then some (m, b) else none
    | _ => none
  match_expr v with
  | BitVec.setWidth _ _ y =>
    match_expr y with
    | BitVec.setWidth _ _ z =>
      match_expr z with
      | HShiftRight.hShiftRight _ _ _ _ x _ =>
        (load x).map fun (m, b) => (m, b, some (mkApp2 (mkConst ``clip_byte) m b))
      | _ => none
    | _ => none
  | _ => (load v).map fun (m, b) => (m, b, none)

mutual

/-- A read that covers several stores of single bytes. Its value is known if
the bytes were loaded from neighboring addresses. -/
partial def gatherBytes (facts : Facts) (m a n : Expr) (size : Nat) :
    MetaM (Option (Expr × Expr)) := do
  let mut state : Option (Expr × Address × Expr) := none
  for i in [0:size] do
    let step := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit i)
    let at_ ← mkAppM ``HAdd.hAdd #[a, step]
    let some (v, h) ← resolve facts m at_ (mkNatLit 1) | return none
    let some (older, b, clip?) := byteSource? v | return none
    let h ← match clip? with
      | some clip => mkEqTrans h clip
      | none => pure h
    let byte ← splitAddress b
    let (older', first, all) := state.getD
      (older, byte, mkApp4 (mkConst ``copy_zero) older m a b)
    unless older' == older do return none
    unless ← sameBase first byte do return none
    let args := #[older, m, a, first.whole, b, first.base, first.off, byte.off, mkNatLit i, all, h,
      first.proof, byte.proof]
    let next ← if let (some u, some u') := (first.lit, byte.lit) then
        unless (u + i) % 2 ^ 64 = u' do return none
        pure (mkAppN (mkConst ``copy_next_at) (args.push truth))
      else
        let some eq ← side (← mkEq byte.off (← mkAppM ``HAdd.hAdd #[first.off, step]))
          | return none
        pure (mkAppN (mkConst ``copy_next) (args.push eq))
    state := some (older, first, next)
  let some (older, first, all) := state | return none
  return some (mkApp3 (mkConst ``readLE) older first.whole n,
    mkAppN (mkConst ``read_copied) #[older, m, a, first.whole, n, all])

/-- The value of a read if a store or a hypothesis determines it. It may also
be a read of an older memory. -/
partial def resolve (facts : Facts) (m a n : Expr) : MetaM (Option (Expr × Expr)) := do
  let target ← regionAt a n
  let stepTo (h older a : Expr) : MetaM (Expr × Expr) := do
    match ← resolve facts older a n with
    | some (v, k) => return (v, ← mkEqTrans h k)
    | none => return (mkApp3 (mkConst ``readLE) older a n, h)
  let step (h older : Expr) : MetaM (Expr × Expr) := stepTo h older a
  let m := m.consumeMData
  let m := if m.isAppOf ``BtcLean.Impl.Btcd.RiscV.store64 then
      (m.getAppArgs).foldl mkApp (mkApp (mkConst ``storeLE) (mkNatLit 8)) else m
  match_expr m with
  | storeLE w older b v =>
    let range ← regionAt b w
    if let some h ← proveApart facts range target then
      return some (← step (mkAppN (mkConst ``read_miss) #[a, b, n, w, h, older, v]) older)
    unless ← sameBase target.start range.start do return none
    let some n' := target.lit | return none
    let some w' := range.lit | return none
    if w' < n' && n' ≤ 8 then return ← gatherBytes facts m a n n'
    let (some o, some o') := (target.start.lit, range.start.lit)
      | unless n' = w' && w' ≤ 8 do return none
        let t := mkNatLit (8 * w')
        let value := mkApp3 (mkConst ``BitVec.setWidth) t (mkNatLit 64)
          (mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit 64) t
            (← mkAppM ``HShiftRight.hShiftRight #[v, mkNatLit 0]))
        let own := mkAppN (mkConst ``read_own) #[n, t, older, b, v, truth, truth]
        if a == b then return some (value, own)
        let some eq ← side (← mkEq target.start.off range.start.off) | return none
        return some (value, mkAppN (mkConst ``read_equal) #[m, target.start.base,
          target.start.off, range.start.off, a, b, value, n, target.start.proof,
          range.start.proof, eq, own])
    unless dist o o' + n' ≤ w' && w' ≤ 8 do return none
    if a == b && n' = w' then
      if w' = 8 then return some (v, mkApp3 (mkConst ``read_eight) older a v)
    if dist o o' = 0 && n' = 8 && w' = 8 then
      return some (v, mkAppN (mkConst ``read_same) #[m, target.start.base, target.start.off,
        range.start.off, a, b, v, n, target.start.proof, range.start.proof, truth,
        mkApp3 (mkConst ``read_eight) older b v])
    let s := 8 * dist o o'
    let t := 8 * n'
    let h := mkAppN (mkConst ``read_within) #[target.start.base, target.start.off,
      range.start.off, a, b, n, w, mkNatLit s, mkNatLit t, target.start.proof, range.start.proof,
      truth, older, v]
    let shifted := mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit 64) (mkNatLit t)
      (← mkAppM ``HShiftRight.hShiftRight #[v, mkNatLit s])
    return some (mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit t) (mkNatLit 64) shifted, h)
  | _ =>
    for (heap, range, h) in facts.zeros do
      if heap == m then
        if let some part ← insideProof target range then
          let (rule, fit) := part
          let rule := if rule then ``read_zeros_at else ``read_zeros
          return some (mkWord 0, mkAppN (mkConst rule) #[m, range.start.whole, target.start.base,
            target.start.off, range.start.off, a, range.size, n, h, target.start.proof,
            range.start.proof, fit])
    for (older, heap, range, src, h) in facts.copies do
      if heap == m && older != m then
        if let some (literal, fit) ← insideProof target range then
          let args := #[older, m, range.start.whole, src, target.start.base, target.start.off,
            range.start.off, a, range.size, n]
          let tail := #[h, target.start.proof, range.start.proof]
          if let (true, some o, some o') := (literal, target.start.lit, range.start.lit) then
            let d := mkNatLit (dist o o')
            let source ← mkAppM ``HAdd.hAdd #[src, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) d]
            let proof := mkAppN (mkConst ``read_copy_at) (args ++ #[d] ++ tail ++ #[fit])
            return some (← stepTo proof older source)
          let source ← mkAppM ``HAdd.hAdd #[src,
            ← mkAppM ``HSub.hSub #[target.start.off, range.start.off]]
          return some (← stepTo (mkAppN (mkConst ``read_copy) (args ++ tail ++ #[fit])) older
            source)
    for (rs, older, heap, h) in facts.changes.reverse do
      if heap == m && older != m then
        if let some clear ← proveClear facts rs a n then
          let one := mkAppN (mkConst ``read_changes) #[older, m, a, n, rs, h, clear]
          return some (← step one older)
    for (set, start, now, h) in facts.stills do
      if now == m && start != m then
        for (set', range, own) in facts.withins do
          if set' == set then
            if let some part ← provePart target range then
              let one := mkAppN (mkConst ``read_still)
                #[set, m, start, a, n, range.whole, h, own, part]
              return some (← step one start)
    for (l, list, rs, older, heap, h) in facts.spares.reverse do
      if heap == m && older != m then
        if let some (i, range, part) ← findPart target l then
          if let some clear ← proveClear facts rs a n then
            let mem := mkApp4 (mkConst ``mem_pick) range.whole list (mkNatLit i)
              (entryProof range.whole)
            let one := mkAppN (mkConst ``read_spares)
              #[list, rs, older, m, a, n, range.whole, h, part, mem, clear]
            return some (← step one older)
    for (heap, b, k, v, h) in facts.values do
      if heap == m && k == n then
        if b.whole == a then return some (v, h)
        if b.lit.isSome && b.lit == target.start.lit then
          if ← sameBase b target.start then
            return some (v, mkAppN (mkConst ``read_same) #[m, b.base, target.start.off, b.off, a,
              b.whole, v, n, target.start.proof, b.proof, truth, h])
        if b.lit.isNone && target.start.lit.isNone then
          if ← sameBase b target.start then
            if let some eq ← side (← mkEq target.start.off b.off) then
              return some (v, mkAppN (mkConst ``read_equal) #[m, b.base, target.start.off, b.off,
                a, b.whole, v, n, target.start.proof, b.proof, eq, h])
    return none

end

/-- Evaluate a read of a chain of stores and calls. -/
simproc_decl readMemory (readLE _ _ _) := fun e => do
  let_expr readLE m a n := e | return .continue
  let some (v, h) ← resolve (← gather) m a n | return .continue
  if v == e then return .continue
  return .visit { expr := v, proof? := some h }

/-- `r ∈ rs` for the entry `i`. -/
private def memProof (rs r : Expr) (i : Nat) : Expr :=
  let t := mkApp2 (mkConst ``Prod [0, 0]) wordType (mkConst ``Nat)
  mkApp4 (mkConst ``mem_pick) r rs (mkNatLit i)
    (mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) t)
      (mkApp2 (mkConst ``Option.some [0]) t r))

/-- A listed range that contains `r`. -/
def proveListed (rs : Expr) (items : List Expr) (r : Region) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let mut i := 0
  for q in items do
    if let some region ← region? q then
      if let some part ← provePart r region then return some (q, part, memProof rs q i)
    i := i + 1
  return none

/-- `∀ q ∈ qs, ∃ r ∈ rs, Part q r`. -/
def proveParts (rs : Expr) (items : List Expr) (qs : Expr) : MetaM (Option Expr) := do
  let some inner ← listItems qs | return none
  let pair := mkApp2 (mkConst ``Prod [0, 0]) wordType (mkConst ``Nat)
  let mut proof := mkApp (mkConst ``parts_nil) rs
  let mut rest := mkApp (mkConst ``List.nil [0]) pair
  for q in inner.reverse do
    let some region ← region? q | return none
    let some (r, part, mem) ← proveListed rs items region | return none
    proof := mkAppN (mkConst ``parts_cons) #[r, q, rs, rest, part, mem, proof]
    rest := mkApp3 (mkConst ``List.cons [0]) pair q rest
  return some proof

/-- `Changes rs start m`. -/
partial def proveChanges (facts : Facts) (rs : Expr) (items : List Expr) (start m : Expr) :
    MetaM (Option Expr) := do
  let m := m.consumeMData
  if m == start then return some (mkApp2 (mkConst ``Changes.refl) rs m)
  let m := if m.isAppOf ``BtcLean.Impl.Btcd.RiscV.store64 then
      (m.getAppArgs).foldl mkApp (mkApp (mkConst ``storeLE) (mkNatLit 8)) else m
  match_expr m with
  | storeLE w older b v =>
    let some h ← proveChanges facts rs items start older | return none
    let some (r, part, mem) ← proveListed rs items (← regionAt b w) | return none
    return some (mkAppN (mkConst ``changes_store) #[older, start, b, w, r, rs, h, part, mem, v])
  | _ =>
    for (qs, older, heap, c) in facts.changes.reverse do
      if heap == m && older != m then
        if let some parts ← proveParts rs items qs then
          if let some h ← proveChanges facts rs items start older then
            return some (mkAppN (mkConst ``changes_call) #[older, m, start, rs, qs, h, c, parts])
    return none

/-- `Away r l`. -/
def proveAway (facts : Facts) (r : Region) (l : Expr) : MetaM (Option Expr) := do
  let some items ← listItems l | return none
  let pair := mkApp2 (mkConst ``Prod [0, 0]) wordType (mkConst ``Nat)
  let mut proof := mkApp (mkConst ``away_nil) r.whole
  let mut rest := mkApp (mkConst ``List.nil [0]) pair
  for s in items.reverse do
    let some two ← region? s | return none
    let some h ← proveApart facts r two | return none
    proof := mkAppN (mkConst ``away_cons) #[rest, r.whole, s, h, proof]
    rest := mkApp3 (mkConst ``List.cons [0]) pair s rest
  return some proof

/-- `Same r start m`. -/
partial def proveSame (facts : Facts) (r : Region) (start m : Expr) : MetaM (Option Expr) := do
  let m := m.consumeMData
  if m == start then return some (mkApp2 (mkConst ``same_refl) m r.whole)
  let m := if m.isAppOf ``BtcLean.Impl.Btcd.RiscV.store64 then
      (m.getAppArgs).foldl mkApp (mkApp (mkConst ``storeLE) (mkNatLit 8)) else m
  match_expr m with
  | storeLE w older b v =>
    let some h ← proveSame facts r start older | return none
    let some apart ← proveApart facts (← regionAt b w) r | return none
    return some (← mkAppM ``same_store #[h, apart, v])
  | _ =>
    for (rs, older, heap, c) in facts.changes.reverse do
      if heap == m && older != m then
        if let some away ← proveAway facts r rs then
          if let some h ← proveSame facts r start older then
            return some (← mkAppM ``same_changes #[h, c, away])
    for (l, list, rs, older, heap, c) in facts.spares.reverse do
      if heap == m && older != m then
        if let some (i, range, part) ← findPart r l then
          if let some away ← proveAway facts r rs then
            if let some h ← proveSame facts r start older then
              let mem := mkApp4 (mkConst ``mem_pick) range.whole list (mkNatLit i)
                (entryProof range.whole)
              return some (← mkAppM ``same_spares #[h, c, part, mem, away])
    for (set, first, heap, h) in facts.stills do
      if heap == m then
        for (set', first', older, k) in facts.stills do
          if older == start && set' == set && first' == first then
            for (set', range, own) in facts.withins do
              if set' == set then
                if let some part ← provePart r range then
                  return some (← mkAppM ``same_still #[k, h, ← mkAppM ``Within.part #[own, part]])
    return none

private def proveSpan (facts : Facts) (permit a n : Expr) : MetaM (Option Expr) := do
  let r ← regionAt a n
  let build (s : Region) (span : Expr) : MetaM (Option Expr) := do
    unless ← sameBase r.start s.start do return none
    let args := #[r.start.base, r.start.off, s.start.off, r.start.whole, s.start.whole, r.size,
      s.size, permit, r.start.proof, s.start.proof]
    if let (some o, some o', some n, some k) := (r.start.lit, s.start.lit, r.lit, s.lit) then
      if dist o o' + n ≤ k then
        return some (mkAppN (mkConst ``span_at) (args ++ #[truth, span]))
      return none
    let goal := leExpr (← mkAppM ``HAdd.hAdd #[← distExpr r.start.off s.start.off, r.size]) s.size
    let some h ← side goal | return none
    return some (mkAppN (mkConst ``span_of) (args ++ #[h, span]))
  for (read, al, s, h) in facts.shown do
    if read == permit then
      if let some h ← build s (mkApp4 (mkConst ``Shown.read) read al s.whole h) then return some h
  for o in facts.owned do
    if o.2.1 == permit then
      if let some h ← build o.2.2.2.1 (spanWrite o) then return some h
  return none

private def proveAccess (facts : Facts) (permit a n : Expr) : MetaM (Option Expr) := do
  let r ← regionAt a n
  let build (al : Expr) (s : Region) (aligned span : Expr) : MetaM (Option Expr) := do
    unless ← sameBase r.start s.start do return none
    let some al' ← getNatValue? al | return none
    let some n' := r.lit | return none
    if al' % n' ≠ 0 then return none
    let args := #[r.start.base, r.start.off, s.start.off, r.start.whole, s.start.whole, r.size,
      s.size, al, permit, r.start.proof, s.start.proof]
    if let (some o, some o', some k) := (r.start.lit, s.start.lit, s.lit) then
      if dist o o' + n' ≤ k && dist o o' % n' = 0 then
        return some (mkAppN (mkConst ``access_at) (args ++ #[truth, aligned, span]))
      return none
    let d ← distExpr r.start.off s.start.off
    let zero := mkNatLit 0
    let modZero (x : Expr) : MetaM Expr := do
      mkEq (← mkAppM ``HMod.hMod #[x, r.size]) zero
    let some h ← side (leExpr (← mkAppM ``HAdd.hAdd #[d, r.size]) s.size) | return none
    let some h1 ← side (← modZero al) | return none
    let some h2 ← side (← modZero (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64])) | return none
    let some h3 ← side (← modZero d) | return none
    return some (mkAppN (mkConst ``access_of) (args ++ #[h, h1, h2, h3, aligned, span]))
  for (read, al, s, h) in facts.shown do
    if read == permit then
      if let some h ← build al s (mkApp4 (mkConst ``Shown.aligned) read al s.whole h)
          (mkApp4 (mkConst ``Shown.read) read al s.whole h) then return some h
  for o in facts.owned do
    if o.2.1 == permit then
      let shown := mkAppN (mkConst ``Owned.toShown) #[o.1, o.2.1, o.2.2.1, o.2.2.2.1.whole,
        o.2.2.2.2]
      if let some h ← build o.2.2.1 o.2.2.2.1
          (mkApp4 (mkConst ``Shown.aligned) o.1 o.2.2.1 o.2.2.2.1.whole shown) (spanWrite o) then
        return some h
  return none

private def provePartOf (facts : Facts) (read : Expr) (write : Option Expr) (al r : Expr) :
    MetaM (Option Expr) := do
  let some r' ← region? r | return none
  match write with
  | none =>
    for (read', al', s, h) in facts.shown do
      if read' == read && al' == al && s.whole == r'.whole then return some h
  | some write =>
    for (read', write', al', s, h) in facts.owned do
      if read' == read && write' == write && al' == al && s.whole == r'.whole then return some h
  let (some i, some n) := (← getNatValue? al, r'.lit) | return none
  let build (rule : Name) (al' : Expr) (s : Region) (perms : Array Expr) (own : Expr) :
      MetaM (Option Expr) := do
    unless ← sameBase r'.start s.start do return none
    let (some a, some k, some o, some o') := (← getNatValue? al', s.lit, r'.start.lit, s.start.lit)
      | return none
    unless a % i = 0 && dist o o' % i = 0 && dist o o' + n ≤ k do return none
    return some (mkAppN (mkConst rule) (#[r'.start.base, r'.start.off, s.start.off, r'.start.whole,
      s.start.whole, r'.size, s.size, al, al'] ++ perms ++ #[r'.start.proof, s.start.proof, truth,
      own]))
  match write with
  | none =>
    for (read', al', s, h) in facts.shown do
      if read' == read then
        if let some h ← build ``shown_at al' s #[read] h then return some h
  | some write =>
    for (read', write', al', s, h) in facts.owned do
      if read' == read && write' == write then
        if let some h ← build ``owned_at al' s #[read, write] h then return some h
  return none

/-- No range overlaps an empty list. -/
theorem pairwise_nil : ([] : List (Word × Nat)).Pairwise Apart := .nil

/-- One more range that does not overlap the others. -/
theorem pairwise_cons {r : Word × Nat} {l : List (Word × Nat)} (h : ∀ q ∈ l, Apart r q)
    (k : l.Pairwise Apart) : (r :: l).Pairwise Apart := List.pairwise_cons.mpr ⟨h, k⟩

/-- Nothing to show for an empty list. -/
theorem all_nil {r : Word × Nat} : ∀ q ∈ ([] : List (Word × Nat)), Apart r q :=
  fun _ mem => by cases mem

/-- One more apart range. -/
theorem all_cons {r s : Word × Nat} {l : List (Word × Nat)} (h : Apart r s)
    (k : ∀ q ∈ l, Apart r q) : ∀ q ∈ s :: l, Apart r q := List.forall_mem_cons.mpr ⟨h, k⟩

private partial def provePairwise (facts : Facts) (items : List Expr) : MetaM (Option Expr) := do
  let pair := mkApp2 (mkConst ``Prod [0, 0]) wordType (mkConst ``Nat)
  let listOf (l : List Expr) : Expr :=
    l.foldr (fun a t => mkApp3 (mkConst ``List.cons [0]) pair a t)
      (mkApp (mkConst ``List.nil [0]) pair)
  match items with
  | [] => return some (mkConst ``pairwise_nil)
  | r :: rest =>
    let some k ← provePairwise facts rest | return none
    let some r' ← region? r | return none
    let mut all := mkApp (mkConst ``all_nil) r
    let mut tail : List Expr := []
    for s in rest.reverse do
      let some s' ← region? s | return none
      let some h ← proveApart facts r' s' | return none
      all := mkAppN (mkConst ``all_cons) #[r, s, listOf tail, h, all]
      tail := s :: tail
    return some (mkAppN (mkConst ``pairwise_cons) #[r, listOf rest, all, k])

/-- A proof of a goal about regions. -/
def proveRegion (type : Expr) : MetaM (Option Expr) := do
  let facts ← gather
  match_expr type with
  | Part r s =>
    let (some r, some s) := (← region? r, ← region? s) | return none
    provePart r s
  | Apart r s =>
    let (some r, some s) := (← region? r, ← region? s) | return none
    proveApart facts r s
  | DisjointRead b w a n =>
    let r ← regionAt b w
    let s ← regionAt a n
    let some h ← proveApart facts r s | return none
    return some (mkAppN (mkConst ``Apart.reads) #[s.whole, b, w, h])
  | Clear rs a n => proveClear facts rs a n
  | Changes rs m heap =>
    let some items ← listItems rs | return none
    proveChanges facts rs items m heap
  | Span permit a n => proveSpan facts permit a n
  | DataAccess permit a n => proveAccess facts permit a n
  | Shown read al r => provePartOf facts read none al r
  | Owned read write al r => provePartOf facts read (some write) al r
  | Covered rs w =>
    let some items ← listItems w | return none
    proveParts w items rs
  | Away r l =>
    let some one ← region? r | return none
    proveAway facts one l
  | Same r m heap =>
    let some one ← region? r | return none
    proveSame facts one m heap
  | Within set r =>
    let some r' ← region? r | return none
    for (set', s, h) in facts.withins do
      if set' == set then
        if let some part ← provePart r' s then
          return some (mkAppN (mkConst ``Within.part) #[set, r, s.whole, h, part])
    return none
  | Fixed write r =>
    let some r' ← region? r | return none
    for (write', s, h) in facts.fixed do
      if write' == write then
        if let some part ← provePart r' s then
          return some (mkAppN (mkConst ``Fixed.part) #[r, s.whole, write, h, part])
    return none
  | List.Pairwise _ rel l =>
    unless rel.isConstOf ``Apart do return none
    let some items ← listItems l | return none
    provePairwise facts items
  | _ => return none

/-- Prove a goal about regions from the hypotheses. -/
elab "region" : tactic => withMainContext do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let type := type.consumeMData
  let some proof ← proveRegion type
    | throwError "no hypothesis gives {type}"
  goal.assign proof
  replaceMainGoal []

end BtcLean.Impl.ISA.Symbolic
