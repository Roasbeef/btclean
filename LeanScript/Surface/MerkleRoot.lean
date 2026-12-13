import LeanScript.Surface.Command
import LeanScript.Pq.Branches
import LeanScript.Pq.Requirements

/-!
  # The `merkleroot` command

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`).

  ```
  merkleroot funding (pAgg : P521Key) (pq1 pq2 : ShrincsKey) where
    | ecc    funding_ecc    => sig pAgg
    | hybrid funding_hybrid => sig pAgg, sig pq1, sig pq2
  ```

  defines a base-layer output with one leaf per branch, in a balanced tree,
  in order. It is the `taproot` command without the key line, since a
  base-layer output commits to the root of its tree and to nothing else,
  and with a leaf kind before each branch name:

  * `ecc`: an ECC leaf. A signature check takes a P-521 key; a SHRINCS key
    is an error.
  * `pqc`: a PQC leaf. A signature check takes a P-521 key or a SHRINCS
    key.
  * `hybrid`: a PQC leaf that checks at least one P-521 key and at least
    one SHRINCS key, the leaf the channel specification calls a hybrid
    leaf. A leaf that does not is an error.

  A branch's requirement list is in script order. Every requirement but
  the last is a verify fragment and the last is the leaf's final fragment,
  with the vocabulary of `LeanScript/Pq/Requirements.lean`. The elaborated
  leaf mentions only the core fragments (`Frag.sigVerify`, `Tail.sig`,
  `Frag.lock`, …), so it is by `rfl` the leaf written with them.

  Parameters carry their well-formedness in their types (`P521Key`,
  `ShrincsKey`, `Hash256`, `LockValue`), so the output is a total function,
  where `taproot` returns an `Option` and checks by computation. The reason
  is that a base-layer key's length selects the signature scheme, so it is
  part of what `sig k` means.

  The command generates

  * the branch type `funding.Branch`, the branch function
    `funding.branch params : funding.Branch → Pq.Leaf` (the leaf of each
    branch) and `funding.mem_branches`, as `taproot` does;
  * `funding params : Pq.Output`, which is
    `Pq.Output.ofBranches (funding.branch params) .funding_ecc
    [.funding_hybrid]`;
  * `funding.witness params rule br ctx signers preimages`: the witness
    spending the output through the leaf of branch `br`, built from signing
    oracles and preimages (`Pq.Output.branchWitness`);
  * `funding.spend`: under the output's `Binding`, an accepted spend is a
    spend of some named branch's leaf whose meaning holds, and that leaf is
    not a disabled ECC leaf; `funding.spend_eccDisabled`: with ECC leaves
    disabled, the branch is a PQC leaf;
  * `funding.spend_of_eval`: a branch whose meaning holds can be spent;
  * `funding.witness_sound`: the witness `funding.witness` returns is
    accepted. Both take CLTV and CSV active, `ShrincsItemSize`, a leaf that
    is not a disabled ECC leaf and room on the stack for the leaf's peak.

  Every theorem is an instance of a generic lemma of
  `LeanScript/Pq/Branches.lean`.
-/

namespace LeanScript

/-- The kind of a base-layer leaf in a `merkleroot` branch. -/
syntax pqLeafKind := &"ecc" <|> &"hybrid" <|> &"pqc"

/-- One named base-layer leaf: `| kind name => requirement, …`. -/
syntax pqBranchAlt := ppLine "| " pqLeafKind ppSpace ident " => " sepBy1(term, ", ")

/-- A base-layer output with named branches, one leaf each:
`merkleroot n params where | kind b => r, … | …`. -/
scoped syntax (name := merklerootCmd) (docComment)? "merkleroot " ident
  (ppSpace bracketedBinder)* " where" pqBranchAlt+ : command

/-- A requirement list as a base-layer leaf of a kind (internal: the
right-hand side of a `merkleroot` branch). -/
scoped syntax (name := pqLeafTerm) "pq_leaf% " pqLeafKind " (" sepBy1(term, ", ") ")" : term

namespace Surface

open Lean Elab Command Term Meta
open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript.Pq

/-- The kind word of a branch: `ecc`, `hybrid` or `pqc`. -/
def leafKindWord (stx : Syntax) : String := stx[0][0].getAtomVal

/-- The key length of a signature requirement of the vocabulary, when the
elaborated requirement is one. -/
def sigKeyLength? (e : Expr) : MetaM (Option Nat) := do
  let fn := e.getAppFn.constName?
  unless fn == some ``Pq.Verify.sig || fn == some ``Pq.Final.sig do return none
  let n ← whnf (← instantiateMVars e.getAppArgs[1]!)
  return n.rawNatLit? <|> n.nat?

/-- Replace a vocabulary word at the head of a requirement by its
definition, so the leaf mentions only the core fragments. -/
def unfoldWord (ns : Name) (e : Expr) : MetaM Expr := do
  match e.getAppFn.constName? with
  | some c =>
    if c.getPrefix == ns then
      match ← unfoldDefinition? e with
      | some e' => return e'.headBeta
      | none => return e
    else return e
  | none => return e

/-- Report a key that has no signature scheme in a leaf of the kind, before
`sig` is elaborated, so the error names the cause. A key whose length
cannot be read is left to `sig` itself. -/
def checkKey (kind : Expr) (k : Term) : TermElabM Unit := do
  let n ← mkFreshExprMVar (mkConst ``Nat)
  let ty ← try
      let e ← elabTerm k none
      synthesizeSyntheticMVarsNoPostponing
      inferType (← instantiateMVars e)
    catch _ => return
  unless ← isDefEq ty (mkApp (mkConst ``BtcLean.Bytes) n) do return
  let n ← whnf (← instantiateMVars n)
  match n.rawNatLit? <|> n.nat? with
  | some 66 => return
  | some 48 =>
    if kind.isConstOf ``LeafKind.ecc then
      throwErrorAt k "a SHRINCS key cannot be checked in an ECC leaf: an ECC leaf checks P-521 \
        keys only. Write the leaf as `hybrid` or `pqc`."
  | some len =>
    throwErrorAt k "a {len}-byte key has no signature scheme: `sig` takes a `P521Key` \
      (66 bytes) or a `ShrincsKey` (48 bytes)"
  | none => return

/-- Elaborate one requirement of a base-layer leaf in the vocabulary
namespace `ns` (`Pq.Verify` or `Pq.Final`), at the type `ty`. Returns the
core fragment and, for a signature requirement, the key's length. -/
def elabPqRequirement (ns : Name) (ty : Expr) (stx : Term) : TermElabM (Expr × Option Nat) := do
  let e ← withTheReader Core.Context
      (fun ctx => { ctx with openDecls := .simple ns [] :: ctx.openDecls }) do
    if let `($f:ident $k) := stx then
      if f.getId == `sig then checkKey ty.appArg! k
    let e ← elabTermEnsuringType stx ty
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  return (← unfoldWord ns e, ← sigKeyLength? e)

/-- The vocabulary word at the head of a requirement, if it is an
identifier or an application of one. -/
def headWord? (stx : Term) : Option Name :=
  match stx with
  | `($f:ident $_*) => some f.getId
  | `($f:ident) => some f.getId
  | _ => none

/-- Elaborate `pq_leaf% kind (a, b, c)`: the leaf of the kind whose verify
fragments are `a` and `b` and whose final fragment is `c`. -/
@[term_elab pqLeafTerm] def elabPqLeafTerm : TermElab := fun stx _ => do
  let word := leafKindWord stx[1]
  let kind := Lean.mkConst (if word == "ecc" then ``LeafKind.ecc else ``LeafKind.pqc)
  let rs : Array Term := stx[3].getSepArgs.map (⟨·⟩)
  let last := rs.back!
  if let some w := headWord? last then
    let env ← getEnv
    if env.contains (``Pq.Verify ++ w) && !env.contains (``Pq.Final ++ w) then
      throwErrorAt last "`{w}` cannot end a leaf: it leaves nothing on the stack for the \
        script's result. Put another requirement after it."
  let mut frags := #[]
  let mut lengths := #[]
  for r in rs.pop do
    let (e, n?) ← elabPqRequirement ``Pq.Verify (mkApp (mkConst ``Pq.Verify) kind) r
    frags := frags.push e
    lengths := lengths.push n?
  let (tail, n?) ← elabPqRequirement ``Pq.Final (mkApp (mkConst ``Pq.Final) kind) last
  lengths := lengths.push n?
  if word == "ecc" && lengths.contains (some 48) then
    throwErrorAt stx[1] "an ECC leaf checks P-521 keys only, and this one has a `sig` of a \
      SHRINCS key. Write the leaf as `hybrid` or `pqc`."
  if word == "hybrid" then
    unless lengths.contains (some 66) && lengths.contains (some 48) do
      throwErrorAt stx[1] "a hybrid leaf checks at least one P-521 key and at least one \
        SHRINCS key; write `pqc` for a PQC leaf that does not"
  let body ← mkListLit (mkConst ``Pq.Frag) frags.toList
  return mkApp3 (mkConst ``Pq.Leaf.mk) kind body tail

/-- The parsed named leaves of a `merkleroot` command: each name with its
kind word and requirement list. -/
def pqBranchAlts (alts : Array Syntax) :
    CommandElabM (Array (Ident × Syntax × Syntax.TSepArray `term ",")) := do
  let mut seen : Array Name := #[]
  let mut out := #[]
  for a in alts do
    let n : Ident := ⟨a[2]⟩
    if seen.contains n.getId then throwErrorAt n "duplicate branch name {n.getId}"
    seen := seen.push n.getId
    out := out.push (n, a[1], ⟨a[4].getArgs⟩)
  return out

/-- How a kind word reads in a generated doc-string. -/
def leafKindText (word : String) : String :=
  if word == "ecc" then "an ECC leaf"
  else if word == "hybrid" then "a hybrid (PQC) leaf"
  else "a PQC leaf"

/-- Generate the witness function and theorems of a base-layer output of
named branches. -/
def genMerkleRootApi (n : Ident) (binders imps : Array (TSyntax ``Parser.Term.bracketedBinder))
    (args : Array Ident) (cs : Array Term) : CommandElabM Unit := do
  let branchTy := sub n `Branch
  let branchFn := sub n `branch
  let first := cs[0]!
  let rest := cs.extract 1
  let out ← `(@$n $args*)
  let fn ← `(@$branchFn $args*)
  let memName := sub n `mem_branches
  let witName := sub n `witness
  elabCommand (← `(def $witName:ident $binders* (rule : Rule) (br : $branchTy)
      (ctx : SpendContext) (signers : Pq.Signers) (preimages : List (List UInt8)) :
      Option (List (List UInt8)) :=
    Pq.Output.branchWitness $fn $first [$rest,*] rule br ctx signers preimages))
  addDoc witName s!"The witness spending `{n.getId}` through the leaf of one branch: the \
    satisfier's stack items from signing oracles and preimages, then the leaf's script and \
    proof."
  let spendName := sub n `spend
  elabCommand (← `(theorem $spendName:ident $imps* (rule : Rule)
      (hbind : ($out).Binding rule) {flags : Flags}
      (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
      (ctx : SpendContext) {wit : List (List UInt8)}
      (h : verifyOutput rule flags ctx wit (($out).root rule) = .ok ()) :
      ∃ br proof stack, ($fn br, proof) ∈ ($out).proofs rule ∧
        wit = Pq.Output.witness stack ($fn br) proof ∧
        ¬ (($fn br).kind = .ecc ∧ rule.eccDisabled = true) ∧
        ($fn br).Eval (Pq.Output.leafEnv rule ctx ($fn br)) stack :=
    Pq.Output.branch_of_verifyOutput $fn $first [$rest,*] (by decide) rule hbind hcltv hcsv
      ctx h))
  addDoc spendName s!"**The spend theorem of `{n.getId}`, by branch.** Under the output's \
    `Binding`, with CLTV and CSV active, every witness the base-layer rule accepts for the \
    output's root is stack items, the script of some branch's leaf and that leaf's proof; \
    the leaf is not a disabled ECC leaf; and its meaning holds on the items under the spend."
  let disName := sub n `spend_eccDisabled
  elabCommand (← `(theorem $disName:ident $imps* (rule : Rule)
      (hdis : rule.eccDisabled = true) (hbind : ($out).Binding rule) {flags : Flags}
      (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
      (ctx : SpendContext) {wit : List (List UInt8)}
      (h : verifyOutput rule flags ctx wit (($out).root rule) = .ok ()) :
      ∃ br proof stack, ($fn br).kind = .pqc ∧ ($fn br, proof) ∈ ($out).proofs rule ∧
        wit = Pq.Output.witness stack ($fn br) proof ∧
        ($fn br).Eval (Pq.Output.leafEnv rule ctx ($fn br)) stack :=
    Pq.Output.pqc_branch_of_verifyOutput $fn $first [$rest,*] (by decide) rule hdis hbind
      hcltv hcsv ctx h))
  addDoc disName s!"**The spend theorem of `{n.getId}` with ECC leaves disabled.** Under the \
    output's `Binding`, with CLTV and CSV active and ECC leaves disabled, every witness the \
    base-layer rule accepts for the output's root is a spend of some branch's PQC leaf whose \
    meaning holds on the stack items under the spend."
  let evalName := sub n `spend_of_eval
  elabCommand (← `(theorem $evalName:ident $imps* (rule : Rule) {flags : Flags}
      (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
      (hsize : Pq.ShrincsItemSize rule) (ctx : SpendContext) (br : $branchTy)
      (stack : List (List UInt8)) {proof : List UInt8}
      (hmem : ($fn br, proof) ∈ ($out).proofs rule)
      (hen : ¬ (($fn br).kind = .ecc ∧ rule.eccDisabled = true))
      (hroom : stack.length + ($fn br).peak ≤ 1000)
      (hev : ($fn br).Eval (Pq.Output.leafEnv rule ctx ($fn br)) stack) :
      verifyOutput rule flags ctx (Pq.Output.witness stack ($fn br) proof) (($out).root rule) =
        .ok () :=
    Pq.Output.verifyOutput_of_branch_eval $fn $first [$rest,*] (by decide) rule hcltv hcsv
      hsize ctx hmem hen hroom hev))
  addDoc evalName s!"**A branch of `{n.getId}` whose meaning holds can be spent.** With CLTV \
    and CSV active and accepted SHRINCS signatures of at least 49 bytes, the witness of stack \
    items, a branch's leaf script and its proof is accepted by the base-layer rule when the \
    leaf is not a disabled ECC leaf, its meaning holds on the items and there is room on the \
    stack for its peak."
  let soundName := sub n `witness_sound
  elabCommand (← `(theorem $soundName:ident $imps* (rule : Rule) {flags : Flags}
      (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
      (hsize : Pq.ShrincsItemSize rule) {br : $branchTy} {ctx : SpendContext}
      {signers : Pq.Signers} {preimages : List (List UInt8)} {wit : List (List UInt8)}
      (h : @$witName $args* rule br ctx signers preimages = some wit)
      (hen : ¬ (($fn br).kind = .ecc ∧ rule.eccDisabled = true))
      (hroom : wit.length + ($fn br).peak ≤ 1002) :
      verifyOutput rule flags ctx wit (($out).root rule) = .ok () :=
    Pq.Output.verifyOutput_of_branchWitness $memName (by decide) rule hcltv hcsv hsize h hen
      hroom))
  addDoc soundName s!"**Branch witnesses of `{n.getId}` are accepted.** With CLTV and CSV \
    active and accepted SHRINCS signatures of at least 49 bytes, the witness built for a \
    branch from signing oracles is accepted by the base-layer rule, when the branch's leaf \
    is not a disabled ECC leaf and the witness leaves room on the stack for the leaf's peak."

/-- Elaborate a `merkleroot` command. -/
@[command_elab merklerootCmd] def elabMerkleRoot : CommandElab := fun stx => do
  let doc? : Option (TSyntax ``Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let n : Ident := ⟨stx[2]⟩
  let binders : Array (TSyntax ``Parser.Term.bracketedBinder) := stx[3].getArgs.map (⟨·⟩)
  let alts ← pqBranchAlts stx[5].getArgs
  let (args, imps) ← paramInfo binders
  let mut alts' := #[]
  for (b, kind, rs) in alts do
    let k : TSyntax ``pqLeafKind := ⟨kind⟩
    let text := s!"{leafKindText (leafKindWord kind)}: {branchRequirementText rs}"
    alts' := alts'.push
      (b, s!"The branch `{b.getId}` of `{n.getId}`, {text}.", ← `(pq_leaf% $k ($rs,*)))
  genBranchesWith n binders alts' (← `(Pq.Leaf))
    s!"The leaf of each branch of `{n.getId}`."
  let cs : Array Term := alts.map fun (b, _) => ⟨(mkIdent (n.getId ++ `Branch ++ b.getId)).raw⟩
  let first := cs[0]!
  let rest := cs.extract 1
  let branchFn := sub n `branch
  elabCommand (← `($[$doc?:docComment]? def $n:ident $binders* : Pq.Output :=
    Pq.Output.ofBranches (@$branchFn $args*) $first [$rest,*]))
  if doc?.isNone then
    addDoc n s!"The base-layer output `{n.getId}`: one leaf per named branch, in a balanced \
      tree, in order."
  genMerkleRootApi n binders imps args cs

end Surface

end LeanScript
