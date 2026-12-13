import LeanScript.Examples.PqOfferedHtlc

/-!
  # Example: who can spend the offered HTLC output

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`), and so is the channel that uses it.
  Nothing here says the channel is secure.

  `Examples/PqOfferedHtlc.lean` writes the output as a `merkleroot` block.
  This module bundles its parameters in a record, `OfferedHtlc`, and states
  the script lengths and who can spend. It is its own module because a
  module declares one type and the block declares `offeredHtlc.Branch`.

  Checked claims:
  * `OfferedHtlc.timeoutEcc_script_length` and the five after it: the
    scripts are 136, 107, 68, 236, 157 and 153 bytes. These are computed
    here; the specification states no sizes for them.
  * `OfferedHtlc.timeoutEcc_eval` and the five after it: the stacks each
    leaf accepts.
  * `OfferedHtlc.spend`: who can spend. Under the output's binding
    hypothesis, a witness the base-layer rule accepts is one of the six
    leaves' script and proof under the stack that leaf accepts. The three
    ECC cases require ECC leaves to be enabled.
  * `OfferedHtlc.disabled_spend`: with ECC leaves disabled, every accepted
    spend is a spend of a hybrid leaf, and so carries a signature item
    accepted under a SHRINCS key as well as one under a P-521 key.

  The converse of `OfferedHtlc.spend` (each listed spend is accepted) is
  the generated `offeredHtlc.spend_of_eval` with the `_eval` lemmas, as in
  `Examples/PqToLocalSpend.lean`; it is not restated here.
-/

namespace LeanScript.Examples

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript.Pq

/-- The keys and hashes of an offered HTLC output, bundled so that the
theorems below can name them. -/
structure OfferedHtlc where
  /-- `local_htlcpubkey`, a P-521 key. -/
  localHtlcKey : P521Key
  /-- `remote_htlcpubkey`, a P-521 key. -/
  remoteHtlcKey : P521Key
  /-- `revocation_pubkey`, a P-521 key. -/
  revocationKey : P521Key
  /-- `local_pq_htlc_key`, a SHRINCS key. -/
  localPqHtlcKey : ShrincsKey
  /-- `remote_pq_htlc_key`, a SHRINCS key. -/
  remotePqHtlcKey : ShrincsKey
  /-- `remote_pq_payment_key`, a SHRINCS key. -/
  remotePqPaymentKey : ShrincsKey
  /-- `remote_pq_revocation_key`, a SHRINCS key. -/
  remotePqRevocationKey : ShrincsKey
  /-- `payment_hash`, a SHA-256 digest. -/
  paymentHash : Hash256
  /-- `per_commitment_hash`, a SHA-256 digest. -/
  commitmentHash : Hash256

namespace OfferedHtlc

variable (p : OfferedHtlc)

/-- The offered HTLC output of the parameters. -/
def output : Pq.Output :=
  offeredHtlc p.localHtlcKey p.remoteHtlcKey p.revocationKey p.localPqHtlcKey p.remotePqHtlcKey
    p.remotePqPaymentKey p.remotePqRevocationKey p.paymentHash p.commitmentHash

/-- The leaf of a branch of the output. -/
def leaf (br : offeredHtlc.Branch) : Pq.Leaf :=
  offeredHtlc.branch p.localHtlcKey p.remoteHtlcKey p.revocationKey p.localPqHtlcKey
    p.remotePqHtlcKey p.remotePqPaymentKey p.remotePqRevocationKey p.paymentHash p.commitmentHash
    br

/-- `offered_timeout_ecc`. -/
abbrev timeoutEcc : Pq.Leaf := p.leaf .timeout_ecc

/-- `offered_success_ecc`. -/
abbrev successEcc : Pq.Leaf := p.leaf .success_ecc

/-- `htlc_revoke_ecc`. -/
abbrev revokeEcc : Pq.Leaf := p.leaf .revoke_ecc

/-- `offered_timeout_hybrid`. -/
abbrev timeoutHybrid : Pq.Leaf := p.leaf .timeout_hybrid

/-- `offered_success_hybrid`. -/
abbrev successHybrid : Pq.Leaf := p.leaf .success_hybrid

/-- `htlc_revoke_hybrid`. -/
abbrev revokeHybrid : Pq.Leaf := p.leaf .revoke_hybrid

/-- `offered_timeout_ecc` is 136 bytes. -/
theorem timeoutEcc_script_length : p.timeoutEcc.script.length = 136 := by
  simp [leaf, offeredHtlc.branch, Pq.Leaf.script, Pq.Leaf.tokens,
    bodyTokens, encodeTokens_length, pushToken, sigToken, Tail.sig, Frag.sigVerify,
    p.localHtlcKey.property, p.remoteHtlcKey.property]

/-- `offered_success_ecc` is 107 bytes. -/
theorem successEcc_script_length : p.successEcc.script.length = 107 := by
  simp [leaf, offeredHtlc.branch, Pq.Leaf.script, Pq.Leaf.tokens,
    bodyTokens, encodeTokens_length, pushToken, sigToken, Frag.sigVerify, Tail.hashLock,
    Tail.ofCond, Cond.tokens, Prim.spec, Prim.tokens, opToken, p.remoteHtlcKey.property,
    p.paymentHash.property]

/-- `htlc_revoke_ecc` is 68 bytes. -/
theorem revokeEcc_script_length : p.revokeEcc.script.length = 68 := by
  simp [leaf, offeredHtlc.branch, Pq.Leaf.script, Pq.Leaf.tokens,
    bodyTokens, encodeTokens_length, pushToken, sigToken, Tail.sig, p.revocationKey.property]

/-- `offered_timeout_hybrid` is 236 bytes. -/
theorem timeoutHybrid_script_length : p.timeoutHybrid.script.length = 236 := by
  simp [leaf, offeredHtlc.branch, Pq.Leaf.script, Pq.Leaf.tokens,
    bodyTokens, encodeTokens_length, pushToken, sigToken, Tail.sig, Frag.sigVerify,
    p.localHtlcKey.property, p.localPqHtlcKey.property, p.remoteHtlcKey.property,
    p.remotePqHtlcKey.property]

/-- `offered_success_hybrid` is 157 bytes. -/
theorem successHybrid_script_length : p.successHybrid.script.length = 157 := by
  simp [leaf, offeredHtlc.branch, Pq.Leaf.script, Pq.Leaf.tokens,
    bodyTokens, encodeTokens_length, pushToken, sigToken, Frag.sigVerify, Tail.hashLock,
    Tail.ofCond, Cond.tokens, Prim.spec, Prim.tokens, opToken, p.remoteHtlcKey.property,
    p.remotePqPaymentKey.property, p.paymentHash.property]

/-- `htlc_revoke_hybrid` is 153 bytes. -/
theorem revokeHybrid_script_length : p.revokeHybrid.script.length = 153 := by
  simp [leaf, offeredHtlc.branch, Pq.Leaf.script, Pq.Leaf.tokens,
    bodyTokens, encodeTokens_length, pushToken, sigToken, Tail.sig, Frag.sigVerify,
    Frag.hashVerify, opToken, p.revocationKey.property, p.commitmentHash.property,
    p.remotePqRevocationKey.property]

/-- `offered_timeout_ecc` accepts exactly two non-empty signature items,
from the top: one accepted under the local HTLC key and one under the
remote HTLC key. -/
theorem timeoutEcc_eval {env : Env} {w : List (List UInt8)} :
    p.timeoutEcc.Eval env w ↔
      ∃ s0 s1, w = [s0, s1] ∧ s0 ≠ [] ∧ env.sigOk s0 p.localHtlcKey.val = true ∧ s1 ≠ [] ∧
        env.sigOk s1 p.remoteHtlcKey.val = true := by
  constructor
  · intro h
    obtain ⟨s0, wr, rfl, n0, k0, h⟩ := Pq.Leaf.eval_sigVerify_cons.mp h
    obtain ⟨s1, rfl, n1, k1⟩ := Pq.Leaf.eval_sig_nil.mp h
    exact ⟨s0, s1, rfl, n0, k0, n1, k1⟩
  · rintro ⟨s0, s1, rfl, n0, k0, n1, k1⟩
    exact Pq.Leaf.eval_sigVerify_cons.mpr ⟨s0, _, rfl, n0, k0,
      Pq.Leaf.eval_sig_nil.mpr ⟨s1, rfl, n1, k1⟩⟩

/-- `offered_success_ecc` accepts exactly two items, from the top: a
non-empty signature item accepted under the remote HTLC key and a 32-byte
SHA-256 preimage of the payment hash. -/
theorem successEcc_eval {env : Env} {w : List (List UInt8)} :
    p.successEcc.Eval env w ↔
      ∃ s x, w = [s, x] ∧ s ≠ [] ∧ env.sigOk s p.remoteHtlcKey.val = true ∧ x.length = 32 ∧
        Sha256.sha256 x = p.paymentHash.val := by
  constructor
  · intro h
    obtain ⟨s, wr, rfl, n, k, h⟩ := Pq.Leaf.eval_sigVerify_cons.mp h
    obtain ⟨x, rfl, hx, hd⟩ := Pq.Leaf.eval_hashLock_nil.mp h
    exact ⟨s, x, rfl, n, k, hx, hd⟩
  · rintro ⟨s, x, rfl, n, k, hx, hd⟩
    exact Pq.Leaf.eval_sigVerify_cons.mpr ⟨s, _, rfl, n, k,
      Pq.Leaf.eval_hashLock_nil.mpr ⟨x, rfl, hx, hd⟩⟩

/-- `htlc_revoke_ecc` accepts exactly one non-empty signature item accepted
under the revocation key. -/
theorem revokeEcc_eval {env : Env} {w : List (List UInt8)} :
    p.revokeEcc.Eval env w ↔
      ∃ sig, w = [sig] ∧ sig ≠ [] ∧ env.sigOk sig p.revocationKey.val = true :=
  Pq.Leaf.eval_sig_nil

/-- `offered_timeout_hybrid` accepts exactly four non-empty signature
items, from the top: accepted under the local HTLC key, the local
post-quantum HTLC key, the remote HTLC key and the remote post-quantum HTLC
key. -/
theorem timeoutHybrid_eval {env : Env} {w : List (List UInt8)} :
    p.timeoutHybrid.Eval env w ↔
      ∃ s0 s1 s2 s3, w = [s0, s1, s2, s3] ∧ s0 ≠ [] ∧ env.sigOk s0 p.localHtlcKey.val = true ∧
        s1 ≠ [] ∧ env.sigOk s1 p.localPqHtlcKey.val = true ∧ s2 ≠ [] ∧
        env.sigOk s2 p.remoteHtlcKey.val = true ∧ s3 ≠ [] ∧
        env.sigOk s3 p.remotePqHtlcKey.val = true := by
  constructor
  · intro h
    obtain ⟨s0, wr, rfl, n0, k0, h⟩ := Pq.Leaf.eval_sigVerify_cons.mp h
    obtain ⟨s1, wr, rfl, n1, k1, h⟩ := Pq.Leaf.eval_sigVerify_cons.mp h
    obtain ⟨s2, wr, rfl, n2, k2, h⟩ := Pq.Leaf.eval_sigVerify_cons.mp h
    obtain ⟨s3, rfl, n3, k3⟩ := Pq.Leaf.eval_sig_nil.mp h
    exact ⟨s0, s1, s2, s3, rfl, n0, k0, n1, k1, n2, k2, n3, k3⟩
  · rintro ⟨s0, s1, s2, s3, rfl, n0, k0, n1, k1, n2, k2, n3, k3⟩
    exact Pq.Leaf.eval_sigVerify_cons.mpr ⟨s0, _, rfl, n0, k0,
      Pq.Leaf.eval_sigVerify_cons.mpr ⟨s1, _, rfl, n1, k1,
        Pq.Leaf.eval_sigVerify_cons.mpr ⟨s2, _, rfl, n2, k2,
          Pq.Leaf.eval_sig_nil.mpr ⟨s3, rfl, n3, k3⟩⟩⟩⟩

/-- `offered_success_hybrid` accepts exactly three items, from the top: a
non-empty signature item accepted under the remote HTLC key, one accepted
under the remote post-quantum payment key, and a 32-byte SHA-256 preimage
of the payment hash. -/
theorem successHybrid_eval {env : Env} {w : List (List UInt8)} :
    p.successHybrid.Eval env w ↔
      ∃ s0 s1 x, w = [s0, s1, x] ∧ s0 ≠ [] ∧ env.sigOk s0 p.remoteHtlcKey.val = true ∧
        s1 ≠ [] ∧ env.sigOk s1 p.remotePqPaymentKey.val = true ∧ x.length = 32 ∧
        Sha256.sha256 x = p.paymentHash.val := by
  constructor
  · intro h
    obtain ⟨s0, wr, rfl, n0, k0, h⟩ := Pq.Leaf.eval_sigVerify_cons.mp h
    obtain ⟨s1, wr, rfl, n1, k1, h⟩ := Pq.Leaf.eval_sigVerify_cons.mp h
    obtain ⟨x, rfl, hx, hd⟩ := Pq.Leaf.eval_hashLock_nil.mp h
    exact ⟨s0, s1, x, rfl, n0, k0, n1, k1, hx, hd⟩
  · rintro ⟨s0, s1, x, rfl, n0, k0, n1, k1, hx, hd⟩
    exact Pq.Leaf.eval_sigVerify_cons.mpr ⟨s0, _, rfl, n0, k0,
      Pq.Leaf.eval_sigVerify_cons.mpr ⟨s1, _, rfl, n1, k1,
        Pq.Leaf.eval_hashLock_nil.mpr ⟨x, rfl, hx, hd⟩⟩⟩

/-- `htlc_revoke_hybrid` accepts exactly three items, from the top: a
non-empty signature item accepted under the revocation key, a SHA-256
preimage of the per-commitment hash, and a non-empty signature item
accepted under the remote post-quantum revocation key. -/
theorem revokeHybrid_eval {env : Env} {w : List (List UInt8)} :
    p.revokeHybrid.Eval env w ↔
      ∃ s0 x s1, w = [s0, x, s1] ∧ s0 ≠ [] ∧ env.sigOk s0 p.revocationKey.val = true ∧
        Sha256.sha256 x = p.commitmentHash.val ∧ s1 ≠ [] ∧
        env.sigOk s1 p.remotePqRevocationKey.val = true := by
  constructor
  · intro h
    obtain ⟨s0, wr, rfl, n0, k0, h⟩ := Pq.Leaf.eval_sigVerify_cons.mp h
    obtain ⟨x, wr, rfl, hx, h⟩ := Pq.Leaf.eval_hashVerify_cons.mp h
    obtain ⟨s1, rfl, n1, k1⟩ := Pq.Leaf.eval_sig_nil.mp h
    exact ⟨s0, x, s1, rfl, n0, k0, hx, n1, k1⟩
  · rintro ⟨s0, x, s1, rfl, n0, k0, hx, n1, k1⟩
    exact Pq.Leaf.eval_sigVerify_cons.mpr ⟨s0, _, rfl, n0, k0,
      Pq.Leaf.eval_hashVerify_cons.mpr ⟨x, _, rfl, hx,
        Pq.Leaf.eval_sig_nil.mpr ⟨s1, rfl, n1, k1⟩⟩⟩

/-- A spend of the hybrid timeout leaf: the four signature items in witness
order (bottom first), then the leaf's script and proof. -/
def TimeoutHybridSpend (rule : Rule) (ctx : SpendContext) (wit : List (List UInt8)) : Prop :=
  ∃ proof s0 s1 s2 s3, (p.timeoutHybrid, proof) ∈ p.output.proofs rule ∧
    wit = [s3, s2, s1, s0, p.timeoutHybrid.script, proof] ∧ s0 ≠ [] ∧
    (Output.leafEnv rule ctx p.timeoutHybrid).sigOk s0 p.localHtlcKey.val = true ∧ s1 ≠ [] ∧
    (Output.leafEnv rule ctx p.timeoutHybrid).sigOk s1 p.localPqHtlcKey.val = true ∧ s2 ≠ [] ∧
    (Output.leafEnv rule ctx p.timeoutHybrid).sigOk s2 p.remoteHtlcKey.val = true ∧ s3 ≠ [] ∧
    (Output.leafEnv rule ctx p.timeoutHybrid).sigOk s3 p.remotePqHtlcKey.val = true

/-- A spend of the hybrid success leaf: a 32-byte preimage of the payment
hash, the remote post-quantum payment key's signature and the remote HTLC
key's signature in witness order, then the leaf's script and proof. -/
def SuccessHybridSpend (rule : Rule) (ctx : SpendContext) (wit : List (List UInt8)) : Prop :=
  ∃ proof s0 s1 x, (p.successHybrid, proof) ∈ p.output.proofs rule ∧
    wit = [x, s1, s0, p.successHybrid.script, proof] ∧ s0 ≠ [] ∧
    (Output.leafEnv rule ctx p.successHybrid).sigOk s0 p.remoteHtlcKey.val = true ∧ s1 ≠ [] ∧
    (Output.leafEnv rule ctx p.successHybrid).sigOk s1 p.remotePqPaymentKey.val = true ∧
    x.length = 32 ∧ Sha256.sha256 x = p.paymentHash.val

/-- A spend of the hybrid revocation leaf: the remote post-quantum
revocation key's signature, a preimage of the per-commitment hash and the
revocation key's signature in witness order, then the leaf's script and
proof. -/
def RevokeHybridSpend (rule : Rule) (ctx : SpendContext) (wit : List (List UInt8)) : Prop :=
  ∃ proof s0 x s1, (p.revokeHybrid, proof) ∈ p.output.proofs rule ∧
    wit = [s1, x, s0, p.revokeHybrid.script, proof] ∧ s0 ≠ [] ∧
    (Output.leafEnv rule ctx p.revokeHybrid).sigOk s0 p.revocationKey.val = true ∧
    Sha256.sha256 x = p.commitmentHash.val ∧ s1 ≠ [] ∧
    (Output.leafEnv rule ctx p.revokeHybrid).sigOk s1 p.remotePqRevocationKey.val = true

/-- **Who can spend an offered HTLC output.** Under the output's binding
hypothesis, with CLTV and CSV active, a witness the base-layer rule accepts
for the output's root is one of six spends, each a stack followed by that
leaf's script and proof (items in witness order, bottom first):

1. ECC leaves enabled, `htlc_revoke_ecc`: the revocation key's signature.
2. ECC leaves enabled, `offered_timeout_ecc`: the remote HTLC key's
   signature, then the local HTLC key's.
3. ECC leaves enabled, `offered_success_ecc`: a 32-byte preimage of the
   payment hash, then the remote HTLC key's signature.
4. `htlc_revoke_hybrid` (`RevokeHybridSpend`).
5. `offered_timeout_hybrid` (`TimeoutHybridSpend`).
6. `offered_success_hybrid` (`SuccessHybridSpend`). -/
theorem spend (rule : Rule) (hbind : p.output.Binding rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {wit : List (List UInt8)}
    (h : verifyOutput rule flags ctx wit (p.output.root rule) = .ok ()) :
    (rule.eccDisabled = false ∧ ∃ proof sig,
        (p.revokeEcc, proof) ∈ p.output.proofs rule ∧
        wit = [sig, p.revokeEcc.script, proof] ∧ sig ≠ [] ∧
        (Output.leafEnv rule ctx p.revokeEcc).sigOk sig p.revocationKey.val = true) ∨
      (rule.eccDisabled = false ∧ ∃ proof s0 s1,
        (p.timeoutEcc, proof) ∈ p.output.proofs rule ∧
        wit = [s1, s0, p.timeoutEcc.script, proof] ∧ s0 ≠ [] ∧
        (Output.leafEnv rule ctx p.timeoutEcc).sigOk s0 p.localHtlcKey.val = true ∧ s1 ≠ [] ∧
        (Output.leafEnv rule ctx p.timeoutEcc).sigOk s1 p.remoteHtlcKey.val = true) ∨
      (rule.eccDisabled = false ∧ ∃ proof s x,
        (p.successEcc, proof) ∈ p.output.proofs rule ∧
        wit = [x, s, p.successEcc.script, proof] ∧ s ≠ [] ∧
        (Output.leafEnv rule ctx p.successEcc).sigOk s p.remoteHtlcKey.val = true ∧
        x.length = 32 ∧ Sha256.sha256 x = p.paymentHash.val) ∨
      p.RevokeHybridSpend rule ctx wit ∨ p.TimeoutHybridSpend rule ctx wit ∨
      p.SuccessHybridSpend rule ctx wit := by
  obtain ⟨br, proof, stack, hmem, rfl, hen, hev⟩ := offeredHtlc.spend rule hbind hcltv hcsv ctx h
  cases br
  · obtain ⟨sig, rfl, n, k⟩ := (p.revokeEcc_eval).mp hev
    exact .inl ⟨by simpa [offeredHtlc.branch] using hen, proof, sig,
      hmem, rfl, n, k⟩
  · obtain ⟨s0, s1, rfl, n0, k0, n1, k1⟩ := (p.timeoutEcc_eval).mp hev
    exact .inr (.inl ⟨by simpa [offeredHtlc.branch] using hen, proof,
      s0, s1, hmem, rfl, n0, k0, n1, k1⟩)
  · obtain ⟨s, x, rfl, n, k, hx, hd⟩ := (p.successEcc_eval).mp hev
    exact .inr (.inr (.inl ⟨by simpa [offeredHtlc.branch] using hen,
      proof, s, x, hmem, rfl, n, k, hx, hd⟩))
  · obtain ⟨s0, x, s1, rfl, n0, k0, hx, n1, k1⟩ := (p.revokeHybrid_eval).mp hev
    exact .inr (.inr (.inr (.inl ⟨proof, s0, x, s1, hmem, rfl, n0, k0, hx, n1, k1⟩)))
  · obtain ⟨s0, s1, s2, s3, rfl, n0, k0, n1, k1, n2, k2, n3, k3⟩ := (p.timeoutHybrid_eval).mp hev
    exact .inr (.inr (.inr (.inr (.inl
      ⟨proof, s0, s1, s2, s3, hmem, rfl, n0, k0, n1, k1, n2, k2, n3, k3⟩))))
  · obtain ⟨s0, s1, x, rfl, n0, k0, n1, k1, hx, hd⟩ := (p.successHybrid_eval).mp hev
    exact .inr (.inr (.inr (.inr (.inr ⟨proof, s0, s1, x, hmem, rfl, n0, k0, n1, k1, hx, hd⟩))))

/-- With ECC leaves disabled, every accepted spend of an offered HTLC
output is a spend of one of the three hybrid leaves, so its witness holds a
signature item accepted under a P-521 key and one accepted under a SHRINCS
key. -/
theorem disabled_spend (rule : Rule) (hdis : rule.eccDisabled = true)
    (hbind : p.output.Binding rule) {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) (ctx : SpendContext) {wit : List (List UInt8)}
    (h : verifyOutput rule flags ctx wit (p.output.root rule) = .ok ()) :
    p.RevokeHybridSpend rule ctx wit ∨ p.TimeoutHybridSpend rule ctx wit ∨
      p.SuccessHybridSpend rule ctx wit := by
  rcases p.spend rule hbind hcltv hcsv ctx h with ⟨hen, -⟩ | ⟨hen, -⟩ | ⟨hen, -⟩ | h
  · rw [hdis] at hen; cases hen
  · rw [hdis] at hen; cases hen
  · rw [hdis] at hen; cases hen
  · exact h

end OfferedHtlc

end LeanScript.Examples
