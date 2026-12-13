import LeanScript.Pq.Signers

/-!
  # Example: the `to_local` output of a post-quantum channel

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`), and so is the channel that uses it.
  Nothing here says the channel is secure.

  The `to_local` output of the channel specification (section 7.1) is a
  base-layer output with four leaves, a delay leaf and a revocation leaf in
  each kind:

  * `to_local_delay_ecc`, ECC:
    `<local_delayedpubkey> OP_CHECKSIGVERIFY <to_self_delay>
    OP_CHECKSEQUENCEVERIFY`.
  * `to_local_revoke_ecc`, ECC: `<revocation_pubkey> OP_CHECKSIG`.
  * `to_local_delay_hybrid`, PQC:
    `<local_delayedpubkey> OP_CHECKSIGVERIFY <local_pq_delayed_key>
    OP_CHECKSIGVERIFY <to_self_delay> OP_CHECKSEQUENCEVERIFY`.
  * `to_local_revoke_hybrid`, PQC:
    `<revocation_pubkey> OP_CHECKSIGVERIFY OP_SHA256 <per_commitment_hash>
    OP_EQUALVERIFY <remote_pq_revocation_key> OP_CHECKSIG`.

  The tree is `branch(branch(delay_ecc, revoke_ecc), branch(delay_hybrid,
  revoke_hybrid))`.

  The delay leaves end in `OP_CHECKSEQUENCEVERIFY`, which leaves its operand
  on the stack as the script's result. The result is true only for a delay
  other than zero, so the theorem below carries `delay ≠ 0` in the delay
  cases: with a zero delay those leaves cannot be spent at all. The delay
  is below `2 ^ 31`, so bit 31 (which turns the opcode into a no-op) is
  clear.

  Checked claims:
  * `ToLocal.delayEcc_script_length`, `ToLocal.revokeEcc_script_length`,
    `ToLocal.delayHybrid_script_length`, `ToLocal.revokeHybrid_script_length`:
    the scripts are 72, 68, 122 and 153 bytes, the figures of the
    specification, when the delay needs a two-byte number
    (`128 ≤ delay < 32768`) and the hash is 32 bytes.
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

/-- The keys and parameters of a `to_local` output. -/
structure ToLocal where
  /-- `local_delayedpubkey`, a P-521 key. -/
  delayedKey : List UInt8
  /-- `revocation_pubkey`, a P-521 key. -/
  revocationKey : List UInt8
  /-- `local_pq_delayed_key`, a SHRINCS key. -/
  pqDelayedKey : List UInt8
  /-- `remote_pq_revocation_key`, a SHRINCS key. -/
  pqRevocationKey : List UInt8
  /-- `per_commitment_hash`, a SHA-256 digest. -/
  commitmentHash : List UInt8
  /-- `to_self_delay`, in the units of `OP_CHECKSEQUENCEVERIFY`. -/
  delay : Nat
  /-- The delayed key is 66 bytes. -/
  delayedKey_length : delayedKey.length = 66
  /-- The revocation key is 66 bytes. -/
  revocationKey_length : revocationKey.length = 66
  /-- The post-quantum delayed key is 48 bytes. -/
  pqDelayedKey_length : pqDelayedKey.length = 48
  /-- The post-quantum revocation key is 48 bytes. -/
  pqRevocationKey_length : pqRevocationKey.length = 48
  /-- The per-commitment hash is 32 bytes. -/
  commitmentHash_length : commitmentHash.length = 32
  /-- The delay is a relative lock time with bit 31 clear. -/
  delay_lt : delay < 2 ^ 31

namespace ToLocal

variable (p : ToLocal)

/-- `to_local_delay_ecc`. -/
def delayEcc : Pq.Leaf :=
  ⟨.ecc, [Frag.p521 p.delayedKey p.delayedKey_length], Tail.lock true p.delay p.delay_lt⟩

/-- `to_local_revoke_ecc`. -/
def revokeEcc : Pq.Leaf := ⟨.ecc, [], Tail.p521 p.revocationKey p.revocationKey_length⟩

/-- `to_local_delay_hybrid`. -/
def delayHybrid : Pq.Leaf :=
  ⟨.pqc, [Frag.p521 p.delayedKey p.delayedKey_length,
      Frag.shrincs p.pqDelayedKey p.pqDelayedKey_length],
    Tail.lock true p.delay p.delay_lt⟩

/-- `to_local_revoke_hybrid`. -/
def revokeHybrid : Pq.Leaf :=
  ⟨.pqc, [Frag.p521 p.revocationKey p.revocationKey_length,
      Frag.hashVerify .sha256 p.commitmentHash (by rw [p.commitmentHash_length]; omega)],
    Tail.shrincs p.pqRevocationKey p.pqRevocationKey_length⟩

/-- The `to_local` output: the ECC leaves under one branch, the PQC leaves
under the other. -/
def output : Pq.Output :=
  ⟨.branch (.branch (.leaf p.delayEcc) (.leaf p.revokeEcc))
    (.branch (.leaf p.delayHybrid) (.leaf p.revokeHybrid))⟩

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
theorem delayEcc_script_length (hlo : 128 ≤ p.delay) (hhi : p.delay < 32768) :
    p.delayEcc.script.length = 72 := by
  simp [delayEcc, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.lock, Frag.p521,
    Frag.sigVerify, encodeTokens_length, pushToken, sigToken, p.delayedKey_length,
    pushNum_data_length_two hlo hhi]

/-- `to_local_revoke_ecc` is 68 bytes. -/
theorem revokeEcc_script_length : p.revokeEcc.script.length = 68 := by
  simp [revokeEcc, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.p521, Tail.sig,
    encodeTokens_length, pushToken, sigToken, p.revocationKey_length]

/-- `to_local_delay_hybrid` is 122 bytes when the delay is a two-byte
number. -/
theorem delayHybrid_script_length (hlo : 128 ≤ p.delay) (hhi : p.delay < 32768) :
    p.delayHybrid.script.length = 122 := by
  simp [delayHybrid, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.lock, Frag.p521,
    Frag.shrincs, Frag.sigVerify, encodeTokens_length, pushToken, sigToken,
    p.delayedKey_length, p.pqDelayedKey_length, pushNum_data_length_two hlo hhi]

/-- `to_local_revoke_hybrid` is 153 bytes. -/
theorem revokeHybrid_script_length : p.revokeHybrid.script.length = 153 := by
  simp [revokeHybrid, Pq.Leaf.script, Pq.Leaf.tokens, bodyTokens, Tail.shrincs, Tail.sig,
    Frag.p521, Frag.sigVerify, Frag.hashVerify, encodeTokens_length, pushToken, sigToken,
    p.revocationKey_length, p.pqRevocationKey_length, p.commitmentHash_length]

/-- `to_local_delay_ecc` accepts exactly one non-empty signature item
accepted under the delayed key, when the delay is not zero and the spend
satisfies it. -/
theorem delayEcc_eval {env : Env} {w : List (List UInt8)} :
    p.delayEcc.Eval env w ↔
      ∃ sig, w = [sig] ∧ sig ≠ [] ∧ env.sigOk sig p.delayedKey = true ∧ p.delay ≠ 0 ∧
        env.sequenceOk p.delay = true := by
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
      ∃ sig, w = [sig] ∧ sig ≠ [] ∧ env.sigOk sig p.revocationKey = true :=
  Pq.Leaf.eval_sig_nil

/-- `to_local_delay_hybrid` accepts exactly two non-empty signature items,
from the top: one accepted under the delayed key and one under the
post-quantum delayed key, when the delay is not zero and the spend
satisfies it. -/
theorem delayHybrid_eval {env : Env} {w : List (List UInt8)} :
    p.delayHybrid.Eval env w ↔
      ∃ s0 s1, w = [s0, s1] ∧ s0 ≠ [] ∧ env.sigOk s0 p.delayedKey = true ∧ s1 ≠ [] ∧
        env.sigOk s1 p.pqDelayedKey = true ∧ p.delay ≠ 0 ∧ env.sequenceOk p.delay = true := by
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
      ∃ s0 x s1, w = [s0, x, s1] ∧ s0 ≠ [] ∧ env.sigOk s0 p.revocationKey = true ∧
        Sha256.sha256 x = p.commitmentHash ∧ s1 ≠ [] ∧
        env.sigOk s1 p.pqRevocationKey = true := by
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

private theorem output_depth : p.output.tree.depth ≤ 128 := by
  simp [output, TapTree.depth]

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
        sig ≠ [] ∧ (Output.leafEnv rule ctx p.delayEcc).sigOk sig p.delayedKey = true ∧
        p.delay ≠ 0 ∧ (Output.leafEnv rule ctx p.delayEcc).sequenceOk p.delay = true) ∨
      (rule.eccDisabled = false ∧ ∃ proof sig,
        (p.revokeEcc, proof) ∈ p.output.proofs rule ∧
        wit = [sig, p.revokeEcc.script, proof] ∧ sig ≠ [] ∧
        (Output.leafEnv rule ctx p.revokeEcc).sigOk sig p.revocationKey = true) ∨
      (∃ proof s0 s1,
        (p.delayHybrid, proof) ∈ p.output.proofs rule ∧
        wit = [s1, s0, p.delayHybrid.script, proof] ∧ s0 ≠ [] ∧
        (Output.leafEnv rule ctx p.delayHybrid).sigOk s0 p.delayedKey = true ∧ s1 ≠ [] ∧
        (Output.leafEnv rule ctx p.delayHybrid).sigOk s1 p.pqDelayedKey = true ∧
        p.delay ≠ 0 ∧ (Output.leafEnv rule ctx p.delayHybrid).sequenceOk p.delay = true) ∨
      ∃ proof s0 x s1,
        (p.revokeHybrid, proof) ∈ p.output.proofs rule ∧
        wit = [s1, x, s0, p.revokeHybrid.script, proof] ∧ s0 ≠ [] ∧
        (Output.leafEnv rule ctx p.revokeHybrid).sigOk s0 p.revocationKey = true ∧
        Sha256.sha256 x = p.commitmentHash ∧ s1 ≠ [] ∧
        (Output.leafEnv rule ctx p.revokeHybrid).sigOk s1 p.pqRevocationKey = true := by
  constructor
  · intro h
    obtain ⟨l, proof, stack, hmem, rfl, hen, hev⟩ :=
      Output.eval_of_verifyOutput _ rule p.output_depth hbind hcltv hcsv ctx h
    have hl := Output.mem_leaves_of_mem_proofs hmem
    simp only [Output.leaves, output, TapTree.leaves, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · obtain ⟨sig, rfl, n, k, hd, hok⟩ := (p.delayEcc_eval).mp hev
      exact .inl ⟨by simpa [delayEcc] using hen, proof, sig, hmem, rfl, n, k, hd, hok⟩
    · obtain ⟨sig, rfl, n, k⟩ := (p.revokeEcc_eval).mp hev
      exact .inr (.inl ⟨by simpa [revokeEcc] using hen, proof, sig, hmem, rfl, n, k⟩)
    · obtain ⟨s0, s1, rfl, n0, k0, n1, k1, hd, hok⟩ := (p.delayHybrid_eval).mp hev
      exact .inr (.inr (.inl ⟨proof, s0, s1, hmem, rfl, n0, k0, n1, k1, hd, hok⟩))
    · obtain ⟨s0, x, s1, rfl, n0, k0, hx, n1, k1⟩ := (p.revokeHybrid_eval).mp hev
      exact .inr (.inr (.inr ⟨proof, s0, x, s1, hmem, rfl, n0, k0, hx, n1, k1⟩))
  · rintro (⟨hdis, proof, sig, hmem, rfl, n, k, hd, hok⟩ | ⟨hdis, proof, sig, hmem, rfl, n, k⟩ |
      ⟨proof, s0, s1, hmem, rfl, n0, k0, n1, k1, hd, hok⟩ |
      ⟨proof, s0, x, s1, hmem, rfl, n0, k0, hx, n1, k1⟩)
    · exact Output.verifyOutput_of_eval _ rule p.output_depth hcltv hcsv hsize ctx hmem
        (by simp [hdis]) (stack := [sig])
        (by simp [Pq.Leaf.peak, bodyPeak, delayEcc, Tail.lock, Frag.p521, Frag.sigVerify])
        ((p.delayEcc_eval).mpr ⟨sig, rfl, n, k, hd, hok⟩)
    · exact Output.verifyOutput_of_eval _ rule p.output_depth hcltv hcsv hsize ctx hmem
        (by simp [hdis]) (stack := [sig])
        (by simp [Pq.Leaf.peak, bodyPeak, revokeEcc, Tail.p521, Tail.sig])
        ((p.revokeEcc_eval).mpr ⟨sig, rfl, n, k⟩)
    · exact Output.verifyOutput_of_eval _ rule p.output_depth hcltv hcsv hsize ctx hmem
        (by simp [delayHybrid]) (stack := [s0, s1])
        (by simp [Pq.Leaf.peak, bodyPeak, delayHybrid, Tail.lock, Frag.p521, Frag.shrincs,
          Frag.sigVerify])
        ((p.delayHybrid_eval).mpr ⟨s0, s1, rfl, n0, k0, n1, k1, hd, hok⟩)
    · exact Output.verifyOutput_of_eval _ rule p.output_depth hcltv hcsv hsize ctx hmem
        (by simp [revokeHybrid]) (stack := [s0, x, s1])
        (by simp [Pq.Leaf.peak, bodyPeak, revokeHybrid, Tail.shrincs, Tail.sig, Frag.p521,
          Frag.sigVerify, Frag.hashVerify])
        ((p.revokeHybrid_eval).mpr ⟨s0, x, s1, rfl, n0, k0, hx, n1, k1⟩)

end ToLocal

end LeanScript.Examples
