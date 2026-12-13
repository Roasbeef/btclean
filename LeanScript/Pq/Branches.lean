import LeanScript.Pq.Signers
import LeanScript.TapBranches

/-!
  # Base-layer outputs of named branches

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`).

  The base-layer counterpart of `LeanScript/TapBranches.lean`, which the
  `merkleroot` command instantiates. `Output.ofBranches f b bs` is the
  output with one leaf per branch name, `f` giving each name's leaf, in a
  balanced tree in the order `b :: bs`: the tree `taproot` builds, with no
  key. It is a total function, since a base-layer leaf carries its own
  well-formedness.

  Checked claims:
  * `Output.leaves_ofBranches`: the leaves are the branches' leaves, in
    order.
  * `Output.depth_ofBranches_le`: the tree is no deeper than the number of
    branches.
  * `Output.branch_of_verifyOutput`: under `Binding`, an accepted spend is
    a spend of some named branch's leaf, not a disabled ECC leaf, whose
    meaning holds on the stack items.
  * `Output.pqc_branch_of_verifyOutput`: with ECC leaves disabled, that
    branch is a PQC leaf.
  * `Output.verifyOutput_of_branch_eval`: a branch whose meaning holds can
    be spent.
  * `Output.mem_proofs_of_branchProof`, `Output.branchProof_isSome`: every
    listed branch has a proof, and it is a proof of that branch's leaf.
  * `Output.verifyOutput_of_branchWitness`: the witness built for a branch
    from signing oracles is accepted.
-/

namespace LeanScript

namespace TapTree

variable {α : Type}

/-- A built tree is no deeper than the number of halvings allowed. -/
theorem depth_build_le : ∀ {n : Nat} {xs : List α} {t : TapTree α}, build n xs = some t →
    t.depth ≤ n
  | _, [], _, h => by simp [build] at h
  | _, [a], t, h => by
    simp only [build, Option.some.injEq] at h
    subst h
    exact Nat.zero_le _
  | 0, _ :: _ :: _, _, h => by simp [build] at h
  | n + 1, a :: b :: rest, t, h => by
    simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨l, hl, r, hr, rfl⟩ := h
    have := depth_build_le hl
    have := depth_build_le hr
    simp only [depth]
    omega

end TapTree

namespace Pq

open BtcLean BtcLean.Script BtcLean.Script.Pq

namespace Output

variable {β : Type}

/-- The tree of branch names: balanced, in the order `b :: bs`. -/
def branchTree (b : β) (bs : List β) : TapTree β :=
  (TapTree.balanced (b :: bs)).getD (.leaf b)

/-- The output with one leaf per branch name, in a balanced tree, in
order. -/
def ofBranches (f : β → Leaf) (b : β) (bs : List β) : Output := ⟨(branchTree b bs).map f⟩

private theorem balanced_branchTree (b : β) (bs : List β) :
    TapTree.balanced (b :: bs) = some (branchTree b bs) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp
    (TapTree.balanced_isSome (xs := b :: bs) (by simp))
  simp [branchTree, ht]

/-- The leaves of an output built from branches are the branches' leaves,
in order. -/
theorem leaves_ofBranches (f : β → Leaf) (b : β) (bs : List β) :
    (ofBranches f b bs).leaves = (b :: bs).map f := by
  rw [leaves, ofBranches, TapTree.leaves_map, TapTree.leaves_balanced (balanced_branchTree b bs)]

/-- The tree of an output built from branches is no deeper than the number
of branches. -/
theorem depth_ofBranches_le (f : β → Leaf) (b : β) (bs : List β) :
    (ofBranches f b bs).tree.depth ≤ bs.length + 1 := by
  rw [ofBranches, TapTree.depth_map]
  exact TapTree.depth_build_le (balanced_branchTree b bs)

/-- **The spend theorem, by branch.** Under `Binding`, for fewer than 129
branches, with CLTV and CSV active, a witness the base-layer rule accepts
for the output's root is stack items, the script of some branch's leaf and
that leaf's proof; the leaf is not a disabled ECC leaf; and its meaning
holds on the items under the spend. -/
theorem branch_of_verifyOutput (f : β → Leaf) (b : β) (bs : List β) (hlen : bs.length < 128)
    (rule : Rule) (hbind : (ofBranches f b bs).Binding rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {wit : List (List UInt8)}
    (h : verifyOutput rule flags ctx wit ((ofBranches f b bs).root rule) = .ok ()) :
    ∃ br proof stack, (f br, proof) ∈ (ofBranches f b bs).proofs rule ∧
      wit = witness stack (f br) proof ∧ ¬ ((f br).kind = .ecc ∧ rule.eccDisabled = true) ∧
      (f br).Eval (leafEnv rule ctx (f br)) stack := by
  obtain ⟨l, proof, stack, hmem, hw, hen, hev⟩ := eval_of_verifyOutput _ rule
    ((depth_ofBranches_le f b bs).trans (by omega)) hbind hcltv hcsv ctx h
  have hl := mem_leaves_of_mem_proofs hmem
  rw [leaves_ofBranches, List.mem_map] at hl
  obtain ⟨br, -, rfl⟩ := hl
  exact ⟨br, proof, stack, hmem, hw, hen, hev⟩

/-- **The spend theorem with ECC leaves disabled.** Under the hypotheses of
`branch_of_verifyOutput`, when the rule has ECC leaves disabled the branch
of an accepted spend is a PQC leaf. -/
theorem pqc_branch_of_verifyOutput (f : β → Leaf) (b : β) (bs : List β)
    (hlen : bs.length < 128) (rule : Rule) (hdis : rule.eccDisabled = true)
    (hbind : (ofBranches f b bs).Binding rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {wit : List (List UInt8)}
    (h : verifyOutput rule flags ctx wit ((ofBranches f b bs).root rule) = .ok ()) :
    ∃ br proof stack, (f br).kind = .pqc ∧ (f br, proof) ∈ (ofBranches f b bs).proofs rule ∧
      wit = witness stack (f br) proof ∧ (f br).Eval (leafEnv rule ctx (f br)) stack := by
  obtain ⟨br, proof, stack, hmem, hw, hen, hev⟩ :=
    branch_of_verifyOutput f b bs hlen rule hbind hcltv hcsv ctx h
  refine ⟨br, proof, stack, ?_, hmem, hw, hev⟩
  cases hk : (f br).kind with
  | ecc => exact absurd ⟨hk, hdis⟩ hen
  | pqc => rfl

/-- **A branch whose meaning holds can be spent.** For fewer than 129
branches, with CLTV and CSV active and accepted SHRINCS signatures of at
least 49 bytes, the witness of stack items, a branch's leaf script and its
proof is accepted when the leaf is not a disabled ECC leaf, its meaning
holds on the items and there is room on the stack for its peak. -/
theorem verifyOutput_of_branch_eval (f : β → Leaf) (b : β) (bs : List β)
    (hlen : bs.length < 128) (rule : Rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (hsize : ShrincsItemSize rule) (ctx : SpendContext) {br : β} {proof : List UInt8}
    {stack : List (List UInt8)} (hmem : (f br, proof) ∈ (ofBranches f b bs).proofs rule)
    (hen : ¬ ((f br).kind = .ecc ∧ rule.eccDisabled = true))
    (hroom : stack.length + (f br).peak ≤ 1000)
    (hev : (f br).Eval (leafEnv rule ctx (f br)) stack) :
    verifyOutput rule flags ctx (witness stack (f br) proof) ((ofBranches f b bs).root rule) =
      .ok () :=
  verifyOutput_of_eval _ rule ((depth_ofBranches_le f b bs).trans (by omega)) hcltv hcsv hsize
    ctx hmem hen hroom hev

/-- The proof of a branch's leaf: the leaf version, then the merkle path. -/
def branchProof [DecidableEq β] (f : β → Leaf) (b : β) (bs : List β) (rule : Rule) (br : β) :
    Option (List UInt8) :=
  ((ofBranches f b bs).proofs rule)[(b :: bs).idxOf br]?.map (·.2)

private theorem map_fst_proofs (d : Output) (rule : Rule) :
    (d.proofs rule).map Prod.fst = d.leaves := by
  rw [proofs, List.map_map, leaves, ← TapTree.map_fst_paths (leafKey rule)]
  rfl

/-- The proof found for a listed branch is a proof of that branch's leaf. -/
theorem mem_proofs_of_branchProof [DecidableEq β] {f : β → Leaf} {b : β} {bs : List β}
    {rule : Rule} {br : β} (hbr : br ∈ b :: bs) {proof : List UInt8}
    (h : branchProof f b bs rule br = some proof) :
    (f br, proof) ∈ (ofBranches f b bs).proofs rule := by
  simp only [branchProof, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have hfst : ((ofBranches f b bs).leaves)[(b :: bs).idxOf br]? = some p.1 := by
    rw [← map_fst_proofs _ rule, List.getElem?_map, hp]
    rfl
  rw [leaves_ofBranches, List.getElem?_map,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hbr), List.getElem_idxOf] at hfst
  simp only [Option.map_some, Option.some.injEq] at hfst
  rw [hfst]
  exact List.mem_of_getElem? hp

/-- Every listed branch has a proof. -/
theorem branchProof_isSome [DecidableEq β] (f : β → Leaf) {b : β} {bs : List β} (rule : Rule)
    {br : β} (hbr : br ∈ b :: bs) : (branchProof f b bs rule br).isSome = true := by
  have hlen : ((ofBranches f b bs).proofs rule).length = (b :: bs).length := by
    rw [← List.length_map (f := Prod.fst), map_fst_proofs, leaves_ofBranches, List.length_map]
  have hlt := List.idxOf_lt_length_of_mem hbr
  simp [branchProof, List.getElem?_eq_getElem (hlen ▸ hlt)]

/-- The witness spending the output through a branch: the satisfier's stack
items for the branch's leaf from oracle-signed material, then the leaf's
script and proof. `none` when the satisfier has nothing to offer. -/
def branchWitness [DecidableEq β] (f : β → Leaf) (b : β) (bs : List β) (rule : Rule) (br : β)
    (ctx : SpendContext) (signers : Signers) (preimages : List (List UInt8)) :
    Option (List (List UInt8)) := do
  let proof ← branchProof f b bs rule br
  let stack ← (f br).satisfy (leafEnv rule ctx (f br))
    (signedMaterial rule ctx (f br) signers preimages)
  pure (witness stack (f br) proof)

/-- **Branch witnesses are accepted.** For fewer than 129 branches, every
name listed, with CLTV and CSV active and accepted SHRINCS signatures of at
least 49 bytes: the witness built for a branch from signing oracles is
accepted by the base-layer rule, when the branch's leaf is not a disabled
ECC leaf and the witness leaves room on the stack for the leaf's peak. -/
theorem verifyOutput_of_branchWitness [DecidableEq β] {f : β → Leaf} {b : β} {bs : List β}
    (hall : ∀ c, c ∈ b :: bs) (hlen : bs.length < 128) (rule : Rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (hsize : ShrincsItemSize rule) {br : β} {ctx : SpendContext} {signers : Signers}
    {preimages : List (List UInt8)} {wit : List (List UInt8)}
    (h : branchWitness f b bs rule br ctx signers preimages = some wit)
    (hen : ¬ ((f br).kind = .ecc ∧ rule.eccDisabled = true))
    (hroom : wit.length + (f br).peak ≤ 1002) :
    verifyOutput rule flags ctx wit ((ofBranches f b bs).root rule) = .ok () := by
  simp only [branchWitness, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨proof, hproof, stack, hsat, rfl⟩ := h
  simp only [witness, List.length_append, List.length_reverse, List.length_cons,
    List.length_nil] at hroom
  exact verifyOutput_of_branch_eval f b bs hlen rule hcltv hcsv hsize ctx
    (mem_proofs_of_branchProof (hall br) hproof) hen (by omega) (Leaf.satisfy_sound hsat)

end Output

end Pq

end LeanScript
