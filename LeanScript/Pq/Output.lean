import LeanScript.Pq.Leaf
import LeanScript.TapOutput
import LeanScript.Leaf

/-!
  # Base-layer outputs: a root-only tree of leaves

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`).

  An `Output` is the base-layer analogue of `TapOutput` without the key
  line: a tree of base-layer leaves, each with its kind. It compiles to the
  tree's merkle root, where a leaf is committed under its kind's leaf
  version (`Output.root`), and to the output script `<version> <root>`
  (`Output.scriptPubKey`). `Output.proofs` pairs each leaf with its proof:
  the leaf version followed by its merkle path.

  The output-level theorem says who can spend. `Output.Binding` is the
  hypothesis `TapOutput` uses for its tree, without the key tweak: no
  tagged-hash input of the tree has a second preimage. It is stated only
  at the output's own inputs and is not assumed anywhere else.

  Checked claims:
  * `parse_encode`, `encode_of_parse`: a proof's bytes and its parsed form
    determine each other.
  * `Output.verifyOutput_iff_executeLeaf`: under `Binding`, for a tree of
    depth at most 128, the base-layer rule accepts a witness for the
    output's root exactly when the witness is stack items, the script of
    one of the output's leaves and that leaf's proof, the leaf is not a
    disabled ECC leaf, and the leaf's execution accepts the items.
  * `Output.eval_of_verifyOutput`: an accepted spend is a spend of one of
    the output's leaves whose meaning holds on the stack items. No resource
    side condition.
  * `Output.verifyOutput_of_eval`: a spend of one of the output's leaves
    whose meaning holds is accepted, given room on the stack and SHRINCS
    signatures of at least 49 bytes. No binding hypothesis.
  * `Output.verifyOutput_iff`: the two together.
  * `Output.leafEnv_sigOk_iff`: what a leaf's signature answer means in
    terms of the rule's verification parameters and the signature hash.
  * `sigWeight_signatureChecker`: every signature item a base-layer leaf's
    checker accepts is at least 50 bytes, when accepted SHRINCS signatures
    are at least 49 bytes.
-/

namespace LeanScript.Pq

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Script.Pq BtcLean.Script.Taproot

/-- Every SHRINCS signature the verification parameter accepts is at least
49 bytes long, so that with its hash-type byte it pays for its own 50 units
of validation weight. -/
def ShrincsItemSize (rule : Rule) : Prop :=
  ∀ key msg sig, rule.schemes.verifyShrincs key msg sig = true → 49 ≤ sig.length

/-- Every signature item a base-layer leaf's checker accepts is at least 50
bytes long, given that accepted SHRINCS signatures are at least 49 bytes. A
P-521 item is 132 or 133 bytes whatever the verification parameter. -/
theorem sigWeight_signatureChecker {rule : Rule} (hsize : ShrincsItemSize rule)
    (kind : LeafKind) (ctx : SpendContext) (leaf : Hash256) :
    SigWeight (Env.tapscript (signatureChecker rule kind ctx leaf)) := by
  intro sig key hok
  rw [Env.tapscript_sigOk_eq_true] at hok
  obtain ⟨scheme, hashType, body, sighash, -, hitem, -, hv⟩ :=
    (verifySignature_eq_ok_iff rule kind ctx leaf sig key 0xFFFFFFFF).mp hok
  cases scheme with
  | p521 =>
    rcases (sigItem_p521_eq_some_iff sig hashType body).mp hitem with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;>
      omega
  | shrincs =>
    have h := (sigItem_shrincs_eq_some_iff sig hashType body).mp hitem
    have := hsize _ _ _ hv
    rw [h, List.length_append, List.length_singleton]
    omega

private theorem flatten_length_of_forall_length :
    ∀ {path : List (List UInt8)}, (∀ e ∈ path, e.length = 32) →
      path.flatten.length = 32 * path.length
  | [], _ => rfl
  | e :: rest, h => by
    have he := h e (by simp)
    have ih := flatten_length_of_forall_length (path := rest) fun x hx => h x (by simp [hx])
    simp only [List.flatten_cons, List.length_append, List.length_cons, he, ih]
    omega

/-- The bytes of a proof with at most 128 path elements of 32 bytes parse
back to the proof. -/
theorem parse_encode {version : UInt8} {path : List (List UInt8)}
    (hlen : ∀ e ∈ path, e.length = 32) (hmax : path.length ≤ 128) :
    MerkleProof.parse (MerkleProof.encode ⟨version, path⟩) = some ⟨version, path⟩ := by
  have hflat := flatten_length_of_forall_length hlen
  have hdiv : path.flatten.length / 32 = path.length := by omega
  simp only [MerkleProof.encode, MerkleProof.parse, MerkleProof.maxPathLength, hdiv]
  simp only [show path.flatten.length % 32 = 0 by omega, hmax, and_self, ite_true,
    TapOutput.chunks_of_forall_length hlen]

/-- A parsed proof encodes to the bytes it was parsed from. -/
theorem encode_of_parse {bytes : List UInt8} {proof : MerkleProof}
    (h : MerkleProof.parse bytes = some proof) : proof.encode = bytes := by
  obtain ⟨version, rest, rfl, hmod, -, rfl⟩ := (MerkleProof.parse_eq_some_iff _ _).mp h
  simp only [MerkleProof.encode, List.cons.injEq, true_and]
  exact TapOutput.flatten_chunks (by omega)

/-- A base-layer output: a tree of base-layer leaves, committed by its
merkle root alone. -/
structure Output where
  /-- The tree of leaves. -/
  tree : TapTree Leaf

namespace Output

/-- What a leaf is committed as: its kind's leaf version and its script. -/
def leafKey (rule : Rule) (l : Leaf) : UInt8 × List UInt8 := (rule.leafVersion l.kind, l.script)

/-- The leaves of the output, left to right. -/
def leaves (d : Output) : List Leaf := d.tree.leaves

/-- The merkle root of the output: the 32-byte witness program. -/
def root (d : Output) (rule : Rule) : List UInt8 := d.tree.root (leafKey rule)

/-- The output script: `<version> <root>`. -/
def scriptPubKey (d : Output) (rule : Rule) : List UInt8 :=
  Script.Pq.scriptPubKey rule (d.root rule)

/-- Each leaf of the output with its proof: the leaf version, then the
merkle path. -/
def proofs (d : Output) (rule : Rule) : List (Leaf × List UInt8) :=
  (d.tree.paths (leafKey rule)).map fun p =>
    (p.1, MerkleProof.encode ⟨rule.leafVersion p.1.kind, p.2⟩)

/-- The witness of a spend through a leaf: the stack items (bottom first),
the leaf script and the proof. -/
def witness (stack : List (List UInt8)) (l : Leaf) (proof : List UInt8) : List (List UInt8) :=
  stack.reverse ++ [l.script, proof]

/-- The signature checker a leaf runs under in a spend. -/
def leafChecker (rule : Rule) (ctx : SpendContext) (l : Leaf) : SignatureChecker :=
  signatureChecker rule l.kind ctx (tapleafHash (rule.leafVersion l.kind) l.script)

/-- The answers of a spend for a leaf: its signature checks and the lock-time
comparisons. -/
def leafEnv (rule : Rule) (ctx : SpendContext) (l : Leaf) : Env :=
  Env.tapscript (leafChecker rule ctx l)

/-- The cryptographic hypothesis of the output-level theorem, stated only at
the output's own inputs: no tagged-hash input of the tree has a second
preimage. -/
def Binding (d : Output) (rule : Rule) : Prop :=
  ∀ x ∈ d.tree.hashInputs (leafKey rule), ∀ y,
    TapTree.taggedHashOf y = TapTree.taggedHashOf x → y = x

/-- What a leaf's signature answer means: an item is accepted under a key
exactly when the key has a scheme in the leaf's kind, the item splits into a
hash type and a signature under that scheme, the signature hash of the
spend for this leaf and hash type is defined, and the scheme's verification
accepts the signature under the key on that hash. -/
theorem leafEnv_sigOk_iff (rule : Rule) (ctx : SpendContext) (l : Leaf) (sig key : List UInt8) :
    (leafEnv rule ctx l).sigOk sig key = true ↔
      ∃ scheme hashType body sighash, keyScheme? l.kind key = some scheme ∧
        sigItem scheme sig = some (hashType, body) ∧
        sigMessage ctx (tapleafHash (rule.leafVersion l.kind) l.script) hashType 0xFFFFFFFF =
          some sighash ∧
        rule.schemes.verify scheme key sighash.bytes body = true := by
  rw [leafEnv, Env.tapscript_sigOk_eq_true]
  exact verifySignature_eq_ok_iff ..

/-- The root of an output is 32 bytes. -/
theorem root_length (d : Output) (rule : Rule) : (d.root rule).length = 32 :=
  TapTree.root_length _ _

/-- Every leaf with a proof is a leaf of the output. -/
theorem mem_leaves_of_mem_proofs {d : Output} {rule : Rule} {l : Leaf} {proof : List UInt8}
    (h : (l, proof) ∈ d.proofs rule) : l ∈ d.leaves := by
  simp only [proofs, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨p, hp, rfl, -⟩ := h
  exact TapTree.mem_leaves_of_mem_paths (leafKey rule) hp

/-- Every leaf of the output has a proof. -/
theorem exists_mem_proofs_of_mem_leaves {d : Output} (rule : Rule) {l : Leaf}
    (h : l ∈ d.leaves) : ∃ proof, (l, proof) ∈ d.proofs rule := by
  obtain ⟨path, hp⟩ := TapTree.exists_mem_paths_of_mem_leaves (leafKey rule) h
  exact ⟨_, List.mem_map.mpr ⟨(l, path), hp, rfl⟩⟩

/-- **Who can spend, at the level of leaf execution.** Under `Binding`, for
a tree of depth at most 128, the base-layer rule accepts a witness for the
output's root exactly when the witness is stack items, the script of one of
the output's leaves and that leaf's proof, the leaf is not a disabled ECC
leaf, and the base-layer execution of the leaf accepts the items. -/
theorem verifyOutput_iff_executeLeaf (d : Output) (rule : Rule) (hdepth : d.tree.depth ≤ 128)
    (hbind : d.Binding rule) (flags : Flags) (ctx : SpendContext)
    (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit (d.root rule) = .ok () ↔
      ∃ l proof stack, (l, proof) ∈ d.proofs rule ∧ wit = witness stack l proof ∧
        ¬ (l.kind = .ecc ∧ rule.eccDisabled = true) ∧
        executeLeaf flags (leafChecker rule ctx l) (witnessSerializedSize wit + 50) l.script
          stack = .ok () := by
  rw [verifyOutput_eq_ok_iff]
  constructor
  · rintro ⟨proof, script, stack, parsed, hw, hparse, hroot, hrun⟩
    obtain ⟨l, hmem, hkey⟩ := TapTree.exists_mem_paths_of_root_eq (leafKey rule) hbind
      (fun e he => MerkleProof.parse_path_element_length hparse he) hroot
    simp only [leafKey, Prod.mk.injEq] at hkey
    obtain ⟨hv, rfl⟩ := hkey
    have hkind : rule.leafKind? parsed.leafVersion = some l.kind := by
      rw [← hv]; exact rule.leafKind?_leafVersion l.kind
    simp only [runLeaf, hkind] at hrun
    refine ⟨l, proof, stack, List.mem_map.mpr ⟨(l, parsed.path), hmem, ?_⟩, hw, ?_, ?_⟩
    · rw [hv]
      exact congrArg (Prod.mk l) (encode_of_parse hparse)
    · intro hdis
      simp [hdis] at hrun
    · by_cases hdis : l.kind = .ecc ∧ rule.eccDisabled = true
      · simp [hdis] at hrun
      · simp only [hdis, ite_false] at hrun
        rw [← hv] at hrun
        exact hrun
  · rintro ⟨l, proof, stack, hmem, rfl, hen, hex⟩
    simp only [proofs, List.mem_map, Prod.mk.injEq] at hmem
    obtain ⟨p, hp, rfl, rfl⟩ := hmem
    refine ⟨_, p.1.script, stack, ⟨rule.leafVersion p.1.kind, p.2⟩, rfl,
      parse_encode (TapTree.path_element_length (leafKey rule) hp)
        ((TapTree.path_length_le_depth (leafKey rule) hp).trans hdepth),
      TapTree.merkleRootOfPath_of_mem_paths (leafKey rule) hp, ?_⟩
    simp only [runLeaf, Rule.leafKind?_leafVersion, hen, ite_false]
    exact hex

/-- **Soundness: every accepted spend is a spend of a leaf.** Under
`Binding`, for a tree of depth at most 128, with CLTV and CSV active, a
witness the base-layer rule accepts for the output's root is stack items,
the script of one of the output's leaves and that leaf's proof, the leaf is
not a disabled ECC leaf, and the leaf's meaning holds on the items under
the spend. -/
theorem eval_of_verifyOutput (d : Output) (rule : Rule) (hdepth : d.tree.depth ≤ 128)
    (hbind : d.Binding rule) {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) (ctx : SpendContext) {wit : List (List UInt8)}
    (h : verifyOutput rule flags ctx wit (d.root rule) = .ok ()) :
    ∃ l proof stack, (l, proof) ∈ d.proofs rule ∧ wit = witness stack l proof ∧
      ¬ (l.kind = .ecc ∧ rule.eccDisabled = true) ∧ l.Eval (leafEnv rule ctx l) stack := by
  obtain ⟨l, proof, stack, hmem, hw, hen, hex⟩ :=
    (verifyOutput_iff_executeLeaf d rule hdepth hbind flags ctx wit).mp h
  exact ⟨l, proof, stack, hmem, hw, hen, l.eval_of_executeLeaf hcltv hcsv hex⟩

/-- **Completeness: a leaf whose meaning holds can be spent.** For a tree
of depth at most 128, with CLTV and CSV active and accepted SHRINCS
signatures of at least 49 bytes, the witness of stack items, a leaf's script
and its proof is accepted by the base-layer rule when the leaf is not a
disabled ECC leaf, its meaning holds on the items, and there is room on the
stack for its peak. -/
theorem verifyOutput_of_eval (d : Output) (rule : Rule) (hdepth : d.tree.depth ≤ 128)
    {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) (hsize : ShrincsItemSize rule) (ctx : SpendContext)
    {l : Leaf} {proof : List UInt8} {stack : List (List UInt8)}
    (hmem : (l, proof) ∈ d.proofs rule) (hen : ¬ (l.kind = .ecc ∧ rule.eccDisabled = true))
    (hroom : stack.length + l.peak ≤ 1000) (hev : l.Eval (leafEnv rule ctx l) stack) :
    verifyOutput rule flags ctx (witness stack l proof) (d.root rule) = .ok () := by
  have hweight : (weightOf stack : Int) ≤
      witnessSerializedSize (witness stack l proof) + 50 := by
    have h₁ := weightOf_le_witnessSerializedSize (witness stack l proof)
    have h₂ : weightOf stack ≤ weightOf (witness stack l proof) := by
      rw [witness, weightOf_append, weightOf_reverse]; omega
    omega
  have hex := l.executeLeaf_of_eval hcltv hcsv
    (sigWeight_signatureChecker hsize l.kind ctx _) hroom hweight hev
  simp only [proofs, List.mem_map, Prod.mk.injEq] at hmem
  obtain ⟨p, hp, rfl, rfl⟩ := hmem
  rw [verifyOutput_eq_ok_iff]
  refine ⟨_, p.1.script, stack, ⟨rule.leafVersion p.1.kind, p.2⟩, rfl,
    parse_encode (TapTree.path_element_length (leafKey rule) hp)
      ((TapTree.path_length_le_depth (leafKey rule) hp).trans hdepth),
    TapTree.merkleRootOfPath_of_mem_paths (leafKey rule) hp, ?_⟩
  simp only [runLeaf, Rule.leafKind?_leafVersion, hen, ite_false]
  exact hex

/-- **Who can spend a base-layer output.** Under `Binding`, for a tree of
depth at most 128, with CLTV and CSV active, accepted SHRINCS signatures of
at least 49 bytes, and room on the stack for every leaf's peak, the
base-layer rule accepts a witness for the output's root exactly when it is
a spend of one of the output's leaves (stack items, the leaf's script, the
leaf's proof) that is not a disabled ECC leaf and whose meaning holds on
the items under the spend. -/
theorem verifyOutput_iff (d : Output) (rule : Rule) (hdepth : d.tree.depth ≤ 128)
    (hbind : d.Binding rule) {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) (hsize : ShrincsItemSize rule) (ctx : SpendContext)
    {wit : List (List UInt8)} (hroom : ∀ l ∈ d.leaves, wit.length + l.peak ≤ 1002) :
    verifyOutput rule flags ctx wit (d.root rule) = .ok () ↔
      ∃ l proof stack, (l, proof) ∈ d.proofs rule ∧ wit = witness stack l proof ∧
        ¬ (l.kind = .ecc ∧ rule.eccDisabled = true) ∧ l.Eval (leafEnv rule ctx l) stack := by
  constructor
  · exact eval_of_verifyOutput d rule hdepth hbind hcltv hcsv ctx
  · rintro ⟨l, proof, stack, hmem, rfl, hen, hev⟩
    have := hroom l (mem_leaves_of_mem_proofs hmem)
    simp only [witness, List.length_append, List.length_reverse, List.length_cons,
      List.length_nil] at this
    exact verifyOutput_of_eval d rule hdepth hcltv hcsv hsize ctx hmem hen (by omega) hev

end Output

end LeanScript.Pq
