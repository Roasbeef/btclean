import LeanScript.Examples.PqToLocal

/-!
  # Example: who can spend the `to_local` output

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`), and so is the channel that uses it.
  Nothing here says the channel is secure.

  `Examples/PqToLocal.lean` writes the output as a `merkleroot` block. This
  module bundles its parameters in a record, `ToLocal`, and states the
  script lengths and who can spend. It is its own module because a module
  declares one type and the block declares `toLocal.Branch`.

  The delay leaves end in `OP_CHECKSEQUENCEVERIFY`, which leaves its operand
  on the stack as the script's result. The result is true only for a delay
  other than zero, so `ToLocal.spend_iff` carries `delay ≠ 0` in the delay
  cases: with a zero delay those leaves cannot be spent at all.

  Checked claims:
  * `ToLocal.delayEcc_script_length`, `ToLocal.revokeEcc_script_length`,
    `ToLocal.delayHybrid_script_length`, `ToLocal.revokeHybrid_script_length`:
    the scripts are 72, 68, 122 and 153 bytes, the figures of the
    specification, when the delay needs a two-byte number
    (`128 ≤ delay < 32768`).
  * `ToLocal.delayEcc_eval`, `ToLocal.revokeEcc_eval`,
    `ToLocal.delayHybrid_eval`, `ToLocal.revokeHybrid_eval`: the stacks each
    leaf accepts.
  * `ToLocal.spend_iff`: who can spend. Under the output's binding
    hypothesis, the base-layer rule accepts a witness exactly when it is
    one of the four leaves' script and proof under the stack that leaf
    accepts: the delayed key's signature after the delay, the revocation
    key's signature, the delayed key's and the post-quantum delayed key's
    signatures after the delay, or the revocation key's signature, the
    preimage of the per-commitment hash and the post-quantum revocation
    key's signature. The two ECC cases require ECC leaves to be enabled.
-/

namespace LeanScript.Examples

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript.Pq

/-- The keys and parameters of a `to_local` output, bundled so that the
theorems below can name them. -/
structure ToLocal where
  /-- `local_delayedpubkey`, a P-521 key. -/
  delayedKey : P521Key
  /-- `revocation_pubkey`, a P-521 key. -/
  revocationKey : P521Key
  /-- `local_pq_delayed_key`, a SHRINCS key. -/
  pqDelayedKey : ShrincsKey
  /-- `remote_pq_revocation_key`, a SHRINCS key. -/
  pqRevocationKey : ShrincsKey
  /-- `per_commitment_hash`, a SHA-256 digest. -/
  commitmentHash : Hash256
  /-- `to_self_delay`, in the units of `OP_CHECKSEQUENCEVERIFY`: a relative
  lock time with bit 31 clear. -/
  delay : LockValue

namespace ToLocal

variable (p : ToLocal)

/-- The `to_local` output of the parameters. -/
def output : Pq.Output :=
  toLocal p.delayedKey p.revocationKey p.pqDelayedKey p.pqRevocationKey p.delay p.commitmentHash

/-- `to_local_delay_ecc`. -/
def delayEcc : Pq.Leaf :=
  toLocal.branch p.delayedKey p.revocationKey p.pqDelayedKey p.pqRevocationKey p.delay
    p.commitmentHash .delay_ecc

/-- `to_local_revoke_ecc`. -/
def revokeEcc : Pq.Leaf :=
  toLocal.branch p.delayedKey p.revocationKey p.pqDelayedKey p.pqRevocationKey p.delay
    p.commitmentHash .revoke_ecc

/-- `to_local_delay_hybrid`. -/
def delayHybrid : Pq.Leaf :=
  toLocal.branch p.delayedKey p.revocationKey p.pqDelayedKey p.pqRevocationKey p.delay
    p.commitmentHash .delay_hybrid

/-- `to_local_revoke_hybrid`. -/
def revokeHybrid : Pq.Leaf :=
  toLocal.branch p.delayedKey p.revocationKey p.pqDelayedKey p.pqRevocationKey p.delay
    p.commitmentHash .revoke_hybrid

private theorem pushNum_data_length_two {n : Nat} (hlo : 128 ≤ n) (hhi : n < 32768) :
    (pushNum n).data.length = 2 := by
  have h : (ScriptNum.encode (n : Int)).length = 2 := by
    have hle := ScriptNum.encode_length_le (n := (n : Int)) (k := 2) (by simp; omega)
    have hgt : ¬ (ScriptNum.encode (n : Int)).length ≤ 1 := by
      intro hlen
      have hbound := ScriptNum.abs_decode_lt (k := 1) hlen
      rw [ScriptNum.decode_encode] at hbound
      simp only [Nat.mul_one, Nat.add_one_sub_one, Nat.abs_cast] at hbound
      norm_num at hbound
      omega
    omega
  simp [pushNum, pushToken, show n ≠ 0 by omega, show ¬ n ≤ 16 by omega, h]

/-- `to_local_delay_ecc` is 72 bytes when the delay is a two-byte number. -/
theorem delayEcc_script_length (hlo : 128 ≤ p.delay.val) (hhi : p.delay.val < 32768) :
    p.delayEcc.script.length = 72 := by
  simp [delayEcc, toLocal.branch, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.lock,
    Frag.sigVerify, encodeTokens_length, pushToken, sigToken, p.delayedKey.property,
    pushNum_data_length_two hlo hhi]

/-- `to_local_revoke_ecc` is 68 bytes. -/
theorem revokeEcc_script_length : p.revokeEcc.script.length = 68 := by
  simp [revokeEcc, toLocal.branch, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.sig,
    encodeTokens_length, pushToken, sigToken, p.revocationKey.property]

/-- `to_local_delay_hybrid` is 122 bytes when the delay is a two-byte
number. -/
theorem delayHybrid_script_length (hlo : 128 ≤ p.delay.val) (hhi : p.delay.val < 32768) :
    p.delayHybrid.script.length = 122 := by
  simp [delayHybrid, toLocal.branch, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.lock,
    Frag.sigVerify, encodeTokens_length, pushToken, sigToken,
    p.delayedKey.property, p.pqDelayedKey.property, pushNum_data_length_two hlo hhi]

/-- `to_local_revoke_hybrid` is 153 bytes. -/
theorem revokeHybrid_script_length : p.revokeHybrid.script.length = 153 := by
  simp [revokeHybrid, toLocal.branch, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.sig,
    Frag.sigVerify, Frag.hashVerify, encodeTokens_length, pushToken, sigToken,
    p.revocationKey.property, p.pqRevocationKey.property, p.commitmentHash.property]

/-- `to_local_delay_ecc` accepts exactly one non-empty signature item
accepted under the delayed key, when the delay is not zero and the spend
satisfies it. -/
theorem delayEcc_eval {env : Env} {w : List (List UInt8)} :
    p.delayEcc.Eval env w ↔
      ∃ sig, w = [sig] ∧ sig ≠ [] ∧ env.sigOk sig p.delayedKey.val = true ∧ p.delay.val ≠ 0 ∧
        env.sequenceOk p.delay.val = true := by
  constructor
  · intro h
    obtain ⟨sig, wr, rfl, n, k, h⟩ := Pq.Leaf.eval_sigVerify_cons.mp h
    obtain ⟨rfl, hd, hok⟩ := Pq.Leaf.eval_lock_nil.mp h
    exact ⟨sig, rfl, n, k, hd, hok⟩
  · rintro ⟨sig, rfl, n, k, hd, hok⟩
    exact Pq.Leaf.eval_sigVerify_cons.mpr ⟨sig, _, rfl, n, k,
      Pq.Leaf.eval_lock_nil.mpr ⟨rfl, hd, hok⟩⟩

/-- `to_local_revoke_ecc` accepts exactly one non-empty signature item
accepted under the revocation key. -/
theorem revokeEcc_eval {env : Env} {w : List (List UInt8)} :
    p.revokeEcc.Eval env w ↔
      ∃ sig, w = [sig] ∧ sig ≠ [] ∧ env.sigOk sig p.revocationKey.val = true :=
  Pq.Leaf.eval_sig_nil

/-- `to_local_delay_hybrid` accepts exactly two non-empty signature items,
from the top: one accepted under the delayed key and one under the
post-quantum delayed key, when the delay is not zero and the spend
satisfies it. -/
theorem delayHybrid_eval {env : Env} {w : List (List UInt8)} :
    p.delayHybrid.Eval env w ↔
      ∃ s0 s1, w = [s0, s1] ∧ s0 ≠ [] ∧ env.sigOk s0 p.delayedKey.val = true ∧ s1 ≠ [] ∧
        env.sigOk s1 p.pqDelayedKey.val = true ∧ p.delay.val ≠ 0 ∧
        env.sequenceOk p.delay.val = true := by
  constructor
  · intro h
    obtain ⟨s0, wr, rfl, n0, k0, h⟩ := Pq.Leaf.eval_sigVerify_cons.mp h
    obtain ⟨s1, wr, rfl, n1, k1, h⟩ := Pq.Leaf.eval_sigVerify_cons.mp h
    obtain ⟨rfl, hd, hok⟩ := Pq.Leaf.eval_lock_nil.mp h
    exact ⟨s0, s1, rfl, n0, k0, n1, k1, hd, hok⟩
  · rintro ⟨s0, s1, rfl, n0, k0, n1, k1, hd, hok⟩
    exact Pq.Leaf.eval_sigVerify_cons.mpr ⟨s0, _, rfl, n0, k0,
      Pq.Leaf.eval_sigVerify_cons.mpr ⟨s1, _, rfl, n1, k1,
        Pq.Leaf.eval_lock_nil.mpr ⟨rfl, hd, hok⟩⟩⟩

/-- `to_local_revoke_hybrid` accepts exactly three items, from the top: a
non-empty signature item accepted under the revocation key, a SHA-256
preimage of the per-commitment hash, and a non-empty signature item
accepted under the post-quantum revocation key. -/
theorem revokeHybrid_eval {env : Env} {w : List (List UInt8)} :
    p.revokeHybrid.Eval env w ↔
      ∃ s0 x s1, w = [s0, x, s1] ∧ s0 ≠ [] ∧ env.sigOk s0 p.revocationKey.val = true ∧
        Sha256.sha256 x = p.commitmentHash.val ∧ s1 ≠ [] ∧
        env.sigOk s1 p.pqRevocationKey.val = true := by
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

private theorem output_depth_le : p.output.tree.depth ≤ 128 :=
  (Output.depth_ofBranches_le _ _ _).trans (by decide)

/-- **Who can spend `to_local`.** Under the output's binding hypothesis,
with CLTV and CSV active and accepted SHRINCS signatures of at least 49
bytes, the base-layer rule accepts a witness for the output's root exactly
in four cases, each the stack below followed by that leaf's script and
proof (items in witness order, bottom first):

1. ECC leaves enabled, `to_local_delay_ecc`: the delayed key's signature;
   the delay is not zero and the input's sequence satisfies it.
2. ECC leaves enabled, `to_local_revoke_ecc`: the revocation key's
   signature.
3. `to_local_delay_hybrid`: the post-quantum delayed key's signature, then
   the delayed key's; the delay is not zero and the input's sequence
   satisfies it.
4. `to_local_revoke_hybrid`: the post-quantum revocation key's signature,
   a preimage of the per-commitment hash, then the revocation key's
   signature. -/
theorem spend_iff (rule : Rule) (hbind : p.output.Binding rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (hsize : ShrincsItemSize rule) (ctx : SpendContext) (wit : List (List UInt8)) :
    verifyOutput rule flags ctx wit (p.output.root rule) = .ok () ↔
      (rule.eccDisabled = false ∧ ∃ proof sig,
        (p.delayEcc, proof) ∈ p.output.proofs rule ∧ wit = [sig, p.delayEcc.script, proof] ∧
        sig ≠ [] ∧ (Output.leafEnv rule ctx p.delayEcc).sigOk sig p.delayedKey.val = true ∧
        p.delay.val ≠ 0 ∧ (Output.leafEnv rule ctx p.delayEcc).sequenceOk p.delay.val = true) ∨
      (rule.eccDisabled = false ∧ ∃ proof sig,
        (p.revokeEcc, proof) ∈ p.output.proofs rule ∧
        wit = [sig, p.revokeEcc.script, proof] ∧ sig ≠ [] ∧
        (Output.leafEnv rule ctx p.revokeEcc).sigOk sig p.revocationKey.val = true) ∨
      (∃ proof s0 s1,
        (p.delayHybrid, proof) ∈ p.output.proofs rule ∧
        wit = [s1, s0, p.delayHybrid.script, proof] ∧ s0 ≠ [] ∧
        (Output.leafEnv rule ctx p.delayHybrid).sigOk s0 p.delayedKey.val = true ∧ s1 ≠ [] ∧
        (Output.leafEnv rule ctx p.delayHybrid).sigOk s1 p.pqDelayedKey.val = true ∧
        p.delay.val ≠ 0 ∧ (Output.leafEnv rule ctx p.delayHybrid).sequenceOk p.delay.val = true) ∨
      ∃ proof s0 x s1,
        (p.revokeHybrid, proof) ∈ p.output.proofs rule ∧
        wit = [s1, x, s0, p.revokeHybrid.script, proof] ∧ s0 ≠ [] ∧
        (Output.leafEnv rule ctx p.revokeHybrid).sigOk s0 p.revocationKey.val = true ∧
        Sha256.sha256 x = p.commitmentHash.val ∧ s1 ≠ [] ∧
        (Output.leafEnv rule ctx p.revokeHybrid).sigOk s1 p.pqRevocationKey.val = true := by
  constructor
  · intro h
    obtain ⟨br, proof, stack, hmem, rfl, hen, hev⟩ := toLocal.spend rule hbind hcltv hcsv ctx h
    cases br
    · obtain ⟨sig, rfl, n, k, hd, hok⟩ := (p.delayEcc_eval).mp hev
      exact .inl ⟨by simpa [toLocal.branch] using hen, proof, sig, hmem, rfl,
        n, k, hd, hok⟩
    · obtain ⟨sig, rfl, n, k⟩ := (p.revokeEcc_eval).mp hev
      exact .inr (.inl ⟨by simpa [toLocal.branch] using hen, proof, sig,
        hmem, rfl, n, k⟩)
    · obtain ⟨s0, s1, rfl, n0, k0, n1, k1, hd, hok⟩ := (p.delayHybrid_eval).mp hev
      exact .inr (.inr (.inl ⟨proof, s0, s1, hmem, rfl, n0, k0, n1, k1, hd, hok⟩))
    · obtain ⟨s0, x, s1, rfl, n0, k0, hx, n1, k1⟩ := (p.revokeHybrid_eval).mp hev
      exact .inr (.inr (.inr ⟨proof, s0, x, s1, hmem, rfl, n0, k0, hx, n1, k1⟩))
  · rintro (⟨hdis, proof, sig, hmem, rfl, n, k, hd, hok⟩ | ⟨hdis, proof, sig, hmem, rfl, n, k⟩ |
      ⟨proof, s0, s1, hmem, rfl, n0, k0, n1, k1, hd, hok⟩ |
      ⟨proof, s0, x, s1, hmem, rfl, n0, k0, hx, n1, k1⟩)
    · exact Output.verifyOutput_of_eval _ rule p.output_depth_le hcltv hcsv hsize ctx hmem
        (by simp [hdis]) (stack := [sig])
        (by simp [Pq.Leaf.peak, bodyPeak, delayEcc, toLocal.branch, Tail.lock, Frag.sigVerify])
        ((p.delayEcc_eval).mpr ⟨sig, rfl, n, k, hd, hok⟩)
    · exact Output.verifyOutput_of_eval _ rule p.output_depth_le hcltv hcsv hsize ctx hmem
        (by simp [hdis]) (stack := [sig])
        (by simp [Pq.Leaf.peak, bodyPeak, revokeEcc, toLocal.branch, Tail.sig])
        ((p.revokeEcc_eval).mpr ⟨sig, rfl, n, k⟩)
    · exact Output.verifyOutput_of_eval _ rule p.output_depth_le hcltv hcsv hsize ctx hmem
        (by simp [delayHybrid, toLocal.branch]) (stack := [s0, s1])
        (by simp [Pq.Leaf.peak, bodyPeak, delayHybrid, toLocal.branch, Tail.lock,
          Frag.sigVerify])
        ((p.delayHybrid_eval).mpr ⟨s0, s1, rfl, n0, k0, n1, k1, hd, hok⟩)
    · exact Output.verifyOutput_of_eval _ rule p.output_depth_le hcltv hcsv hsize ctx hmem
        (by simp [revokeHybrid, toLocal.branch]) (stack := [s0, x, s1])
        (by simp [Pq.Leaf.peak, bodyPeak, revokeHybrid, toLocal.branch, Tail.sig,
          Frag.sigVerify, Frag.hashVerify])
        ((p.revokeHybrid_eval).mpr ⟨s0, x, s1, rfl, n0, k0, hx, n1, k1⟩)

end ToLocal

end LeanScript.Examples
