import LeanScript.Surface.MerkleRoot

/-!
  # Example: the funding output of a post-quantum channel

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`), and so is the channel that uses it.
  Nothing here says the channel is secure.

  The funding output of the channel specification (document 3, section 3) is a
  base-layer output with two leaves:

  * `funding_ecc`, an ECC leaf: `<P_agg> OP_CHECKSIG`, spent with one P-521
    signature under the aggregate key.
  * `funding_hybrid`, a PQC leaf:
    `<P_agg> OP_CHECKSIGVERIFY <pq_funding_1> OP_CHECKSIGVERIFY
    <pq_funding_2> OP_CHECKSIG`, spent with a P-521 signature under the
    aggregate key and a SHRINCS signature under each party's key. Its
    witness is `<pq_sig_2> <pq_sig_1> <sig>`, bottom first.

  The output is written with the `merkleroot` command
  (`LeanScript/Surface/MerkleRoot.lean`), one named branch per leaf. The
  keys are typed, so the declaration says which scheme checks each one and
  no length proof appears. `funding_eq_core` gives the same output with the
  core constructors.

  The model does not know that `P_agg` is a MuSig2 aggregate: it is a
  66-byte key, and "signed by `P_agg`" means the P-521 verification
  parameter accepts a signature under it.

  Checked claims:
  * `funding_eq_core`: the output is the tree of the two leaves written
    with `Frag` and `Tail` constructors and explicit length proofs.
  * `fundingEcc_script_length`, `fundingHybrid_script_length`: the scripts
    are 68 and 168 bytes for every choice of keys, the figures of the
    specification. `Tests/PqBase.lean` repeats the check on concrete keys
    with `#guard`.
  * `fundingEcc_eval`, `fundingHybrid_eval`: the stacks each leaf accepts.
  * `funding_spend_iff`: who can spend. Under the output's binding
    hypothesis, the base-layer rule accepts a witness exactly when ECC
    leaves are enabled and it is `funding_ecc`'s script and proof under one
    non-empty signature item accepted for `P_agg`, or it is
    `funding_hybrid`'s script and proof under three non-empty signature
    items accepted for `P_agg`, `pq_funding_1` and `pq_funding_2`.
  * `funding_disabled_spend`: with ECC leaves disabled, every accepted
    spend carries all three signatures.
-/

namespace LeanScript.Examples

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript.Pq

/-- The funding output: `funding_ecc`, `<P_agg> OP_CHECKSIG` in an ECC leaf,
and `funding_hybrid`, `<P_agg> OP_CHECKSIGVERIFY <pq_funding_1>
OP_CHECKSIGVERIFY <pq_funding_2> OP_CHECKSIG` in a PQC leaf, under one
branch. -/
merkleroot funding (pAgg : P521Key) (pq1 pq2 : ShrincsKey) where
  | ecc    funding_ecc    => sig pAgg
  | hybrid funding_hybrid => sig pAgg, sig pq1, sig pq2

variable (pAgg : P521Key) (pq1 pq2 : ShrincsKey)

/-- The funding output is the hand-written core term: the branch of an ECC
leaf that ends in the aggregate key's check and a PQC leaf that verifies
the aggregate key and the first SHRINCS key and ends in the second SHRINCS
key's check. -/
theorem funding_eq_core (pAgg : P521Key) (pq1 pq2 : ShrincsKey) :
    funding pAgg pq1 pq2 =
      ⟨.branch (.leaf ⟨.ecc, [], Tail.p521 pAgg.val pAgg.property⟩)
        (.leaf ⟨.pqc, [Frag.p521 pAgg.val pAgg.property, Frag.shrincs pq1.val pq1.property],
          Tail.shrincs pq2.val pq2.property⟩)⟩ := rfl

/-- The leaf `funding_ecc`. -/
abbrev fundingEcc (pAgg : P521Key) (pq1 pq2 : ShrincsKey) : Pq.Leaf :=
  funding.branch pAgg pq1 pq2 .funding_ecc

/-- The leaf `funding_hybrid`. -/
abbrev fundingHybrid (pAgg : P521Key) (pq1 pq2 : ShrincsKey) : Pq.Leaf :=
  funding.branch pAgg pq1 pq2 .funding_hybrid

/-- `funding_ecc` is 68 bytes. -/
theorem fundingEcc_script_length : (fundingEcc pAgg pq1 pq2).script.length = 68 := by
  simp [fundingEcc, funding.branch, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.sig,
    encodeTokens_length, pushToken, sigToken, pAgg.property]

/-- `funding_hybrid` is 168 bytes. -/
theorem fundingHybrid_script_length :
    (fundingHybrid pAgg pq1 pq2).script.length = 168 := by
  simp [fundingHybrid, funding.branch, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.sig,
    Frag.sigVerify, encodeTokens_length, pushToken, sigToken, pAgg.property, pq1.property,
    pq2.property]

/-- `funding_ecc` accepts exactly one non-empty signature item accepted
under `P_agg`. -/
theorem fundingEcc_eval {env : Env} {w : List (List UInt8)} :
    (fundingEcc pAgg pq1 pq2).Eval env w ↔
      ∃ sig, w = [sig] ∧ sig ≠ [] ∧ env.sigOk sig pAgg.val = true :=
  Pq.Leaf.eval_sig_nil

/-- `funding_hybrid` accepts exactly three non-empty signature items, from
the top: one accepted under `P_agg`, one under `pq_funding_1`, one under
`pq_funding_2`. -/
theorem fundingHybrid_eval {env : Env} {w : List (List UInt8)} :
    (fundingHybrid pAgg pq1 pq2).Eval env w ↔
      ∃ s0 s1 s2, w = [s0, s1, s2] ∧ s0 ≠ [] ∧ env.sigOk s0 pAgg.val = true ∧
        s1 ≠ [] ∧ env.sigOk s1 pq1.val = true ∧ s2 ≠ [] ∧ env.sigOk s2 pq2.val = true := by
  constructor
  · intro h
    obtain ⟨s0, wr, rfl, n0, k0, h⟩ := Pq.Leaf.eval_sigVerify_cons.mp h
    obtain ⟨s1, wr, rfl, n1, k1, h⟩ := Pq.Leaf.eval_sigVerify_cons.mp h
    obtain ⟨s2, rfl, n2, k2⟩ := Pq.Leaf.eval_sig_nil.mp h
    exact ⟨s0, s1, s2, rfl, n0, k0, n1, k1, n2, k2⟩
  · rintro ⟨s0, s1, s2, rfl, n0, k0, n1, k1, n2, k2⟩
    exact Pq.Leaf.eval_sigVerify_cons.mpr ⟨s0, _, rfl, n0, k0,
      Pq.Leaf.eval_sigVerify_cons.mpr ⟨s1, _, rfl, n1, k1,
        Pq.Leaf.eval_sig_nil.mpr ⟨s2, rfl, n2, k2⟩⟩⟩

omit pAgg pq1 pq2 in
/-- **Who can spend the funding output.** Under the output's binding
hypothesis, with CLTV and CSV active and accepted SHRINCS signatures of at
least 49 bytes, the base-layer rule accepts a witness for the funding
output's root exactly in two cases. Either ECC leaves are enabled and the
witness is one non-empty signature item accepted under `P_agg`, then
`funding_ecc`'s script and proof. Or the witness is three non-empty
signature items, accepted under `pq_funding_2`, `pq_funding_1` and `P_agg`
in witness order, then `funding_hybrid`'s script and proof. -/
theorem funding_spend_iff {pAgg : P521Key} {pq1 pq2 : ShrincsKey} (rule : Rule)
    (hbind : (funding pAgg pq1 pq2).Binding rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (hsize : ShrincsItemSize rule)
    (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit ((funding pAgg pq1 pq2).root rule) = .ok () ↔
      (rule.eccDisabled = false ∧ ∃ proof sig,
        (fundingEcc pAgg pq1 pq2, proof) ∈ (funding pAgg pq1 pq2).proofs rule ∧
        wit = [sig, (fundingEcc pAgg pq1 pq2).script, proof] ∧ sig ≠ [] ∧
        (Output.leafEnv rule ctx (fundingEcc pAgg pq1 pq2)).sigOk sig pAgg.val =
          true) ∨
      ∃ proof s0 s1 s2,
        (fundingHybrid pAgg pq1 pq2, proof) ∈ (funding pAgg pq1 pq2).proofs rule ∧
        wit = [s2, s1, s0, (fundingHybrid pAgg pq1 pq2).script, proof] ∧
        s0 ≠ [] ∧
        (Output.leafEnv rule ctx (fundingHybrid pAgg pq1 pq2)).sigOk s0 pAgg.val =
          true ∧
        s1 ≠ [] ∧
        (Output.leafEnv rule ctx (fundingHybrid pAgg pq1 pq2)).sigOk s1 pq1.val =
          true ∧
        s2 ≠ [] ∧
        (Output.leafEnv rule ctx (fundingHybrid pAgg pq1 pq2)).sigOk s2 pq2.val =
          true := by
  constructor
  · intro h
    obtain ⟨br, proof, stack, hmem, rfl, hen, hev⟩ := funding.spend rule hbind hcltv hcsv ctx h
    cases br
    · obtain ⟨sig, rfl, n, k⟩ := (fundingEcc_eval pAgg pq1 pq2).mp hev
      refine .inl ⟨?_, proof, sig, hmem, rfl, n, k⟩
      simpa [funding.branch] using hen
    · obtain ⟨s0, s1, s2, rfl, n0, k0, n1, k1, n2, k2⟩ := (fundingHybrid_eval pAgg pq1 pq2).mp hev
      exact .inr ⟨proof, s0, s1, s2, hmem, rfl, n0, k0, n1, k1, n2, k2⟩
  · rintro (⟨hdis, proof, sig, hmem, rfl, n, k⟩ |
      ⟨proof, s0, s1, s2, hmem, rfl, n0, k0, n1, k1, n2, k2⟩)
    · exact funding.spend_of_eval rule hcltv hcsv hsize ctx .funding_ecc [sig] hmem
        (by simp [hdis])
        (by simp [funding.branch, Pq.Leaf.peak, bodyPeak, Tail.sig])
        ((fundingEcc_eval pAgg pq1 pq2).mpr ⟨sig, rfl, n, k⟩)
    · exact funding.spend_of_eval rule hcltv hcsv hsize ctx .funding_hybrid
        [s0, s1, s2] hmem (by simp [funding.branch])
        (by simp [funding.branch, Pq.Leaf.peak, bodyPeak, Tail.sig,
          Frag.sigVerify])
        ((fundingHybrid_eval pAgg pq1 pq2).mpr ⟨s0, s1, s2, rfl, n0, k0, n1, k1, n2, k2⟩)

omit pAgg pq1 pq2 in
/-- With ECC leaves disabled, every accepted spend of the funding output
is a spend of `funding_hybrid` whose witness holds a signature item
accepted under each of `P_agg`, `pq_funding_1` and `pq_funding_2`. -/
theorem funding_disabled_spend {pAgg : P521Key} {pq1 pq2 : ShrincsKey} (rule : Rule)
    (hdis : rule.eccDisabled = true)
    (hbind : (funding pAgg pq1 pq2).Binding rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (hsize : ShrincsItemSize rule) (ctx : SpendContext) {wit : List (List UInt8)}
    (h : verifyOutput rule flags ctx wit ((funding pAgg pq1 pq2).root rule) = .ok ()) :
    ∃ proof s0 s1 s2,
      wit = [s2, s1, s0, (fundingHybrid pAgg pq1 pq2).script, proof] ∧
      (Output.leafEnv rule ctx (fundingHybrid pAgg pq1 pq2)).sigOk s0 pAgg.val =
        true ∧
      (Output.leafEnv rule ctx (fundingHybrid pAgg pq1 pq2)).sigOk s1 pq1.val =
        true ∧
      (Output.leafEnv rule ctx (fundingHybrid pAgg pq1 pq2)).sigOk s2 pq2.val =
        true := by
  rcases (funding_spend_iff rule hbind hcltv hcsv hsize ctx wit).mp h with
    ⟨hen, -⟩ | ⟨proof, s0, s1, s2, -, hw, -, k0, -, k1, -, k2⟩
  · rw [hdis] at hen
    cases hen
  · exact ⟨proof, s0, s1, s2, hw, k0, k1, k2⟩

end LeanScript.Examples
