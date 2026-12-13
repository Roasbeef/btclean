import LeanScript.Surface.MerkleRoot

/-!
  # Example: the offered HTLC output of a post-quantum channel

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`), and so is the channel that uses it.
  Nothing here says the channel is secure.

  The offered HTLC output of the channel specification (section 4.4) is a
  base-layer output with six leaves, a timeout leaf, a success leaf and a
  revocation leaf in each kind:

  * `offered_timeout_ecc`, ECC:
    `<local_htlcpubkey> OP_CHECKSIGVERIFY <remote_htlcpubkey> OP_CHECKSIG`.
  * `offered_success_ecc`, ECC:
    `<remote_htlcpubkey> OP_CHECKSIGVERIFY OP_SIZE 32 OP_EQUALVERIFY
    OP_SHA256 <payment_hash> OP_EQUAL`.
  * `htlc_revoke_ecc`, ECC: `<revocation_pubkey> OP_CHECKSIG`.
  * `offered_timeout_hybrid`, PQC: the timeout script with each key check
    followed by the matching SHRINCS key check.
  * `offered_success_hybrid`, PQC:
    `<remote_htlcpubkey> OP_CHECKSIGVERIFY <remote_pq_payment_key>
    OP_CHECKSIGVERIFY OP_SIZE 32 OP_EQUALVERIFY OP_SHA256 <payment_hash>
    OP_EQUAL`.
  * `htlc_revoke_hybrid`, PQC:
    `<revocation_pubkey> OP_CHECKSIGVERIFY OP_SHA256 <per_commitment_hash>
    OP_EQUALVERIFY <remote_pq_revocation_key> OP_CHECKSIG`.

  The output uses both hash locks of the vocabulary. `sha256 paymentHash`
  is the lock of the consensus condition language, which requires a
  32-byte preimage; `sha256Unsized revHash` checks no size. The timeout
  leaves hold no lock time: the delay is the lock time of the HTLC-timeout
  transaction that both HTLC keys sign.

  The specification's tree is `branch(branch(branch(timeout, success),
  revoke), …)` in each half. The command builds a balanced tree in the
  order written, which for three leaves is `branch(first, branch(second,
  third))`, so each half lists the revocation leaf first. A branch hash
  sorts its two children, so the side a subtree is on does not change the
  root; only which leaves share a branch does, and that is the
  specification's grouping. `offeredHtlc_eq_core` states the tree.

  Checked claims:
  * `offeredHtlc_eq_core`: the output is the tree of the six leaves written
    with `Frag` and `Tail` constructors and explicit length proofs.
  * The block generates `offeredHtlc.spend`, `offeredHtlc.spend_eccDisabled`,
    `offeredHtlc.spend_of_eval` and `offeredHtlc.witness_sound`.
    `Examples/PqOfferedHtlcSpend.lean` reads them leaf by leaf: the script
    lengths and `OfferedHtlc.spend`, which lists who can spend.
-/

namespace LeanScript.Examples

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript.Pq

/-- The offered HTLC output: a revocation leaf, a timeout leaf and a
success leaf in each kind, the ECC leaves under one branch and the hybrid
leaves under the other. -/
merkleroot offeredHtlc (localHtlc remoteHtlc revocation : P521Key)
    (localPqHtlc remotePqHtlc remotePqPayment remotePqRevocation : ShrincsKey)
    (paymentHash revHash : Hash256) where
  | ecc    revoke_ecc     => sig revocation
  | ecc    timeout_ecc    => sig localHtlc, sig remoteHtlc
  | ecc    success_ecc    => sig remoteHtlc, sha256 paymentHash
  | hybrid revoke_hybrid  => sig revocation, sha256Unsized revHash, sig remotePqRevocation
  | hybrid timeout_hybrid => sig localHtlc, sig localPqHtlc, sig remoteHtlc, sig remotePqHtlc
  | hybrid success_hybrid => sig remoteHtlc, sig remotePqPayment, sha256 paymentHash

/-- The offered HTLC output is the hand-written core term: the six leaves
written with `Frag` and `Tail` constructors and explicit length proofs. In
each half the revocation leaf is one child and the branch of the timeout
and success leaves is the other. -/
theorem offeredHtlc_eq_core (localHtlc remoteHtlc revocation : P521Key)
    (localPqHtlc remotePqHtlc remotePqPayment remotePqRevocation : ShrincsKey)
    (paymentHash revHash : Hash256) :
    offeredHtlc localHtlc remoteHtlc revocation localPqHtlc remotePqHtlc remotePqPayment
        remotePqRevocation paymentHash revHash =
      ⟨.branch
        (.branch
          (.leaf ⟨.ecc, [], Tail.p521 revocation.val revocation.property⟩)
          (.branch
            (.leaf ⟨.ecc, [Frag.p521 localHtlc.val localHtlc.property],
              Tail.p521 remoteHtlc.val remoteHtlc.property⟩)
            (.leaf ⟨.ecc, [Frag.p521 remoteHtlc.val remoteHtlc.property],
              Tail.hashLock .sha256 paymentHash.val paymentHash.property⟩)))
        (.branch
          (.leaf ⟨.pqc, [Frag.p521 revocation.val revocation.property,
              Frag.hashVerify .sha256 revHash.val (by rw [revHash.property]; omega)],
            Tail.shrincs remotePqRevocation.val remotePqRevocation.property⟩)
          (.branch
            (.leaf ⟨.pqc, [Frag.p521 localHtlc.val localHtlc.property,
                Frag.shrincs localPqHtlc.val localPqHtlc.property,
                Frag.p521 remoteHtlc.val remoteHtlc.property],
              Tail.shrincs remotePqHtlc.val remotePqHtlc.property⟩)
            (.leaf ⟨.pqc, [Frag.p521 remoteHtlc.val remoteHtlc.property,
                Frag.shrincs remotePqPayment.val remotePqPayment.property],
              Tail.hashLock .sha256 paymentHash.val paymentHash.property⟩)))⟩ := rfl

end LeanScript.Examples
