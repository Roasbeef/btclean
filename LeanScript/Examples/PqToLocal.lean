import LeanScript.Surface.MerkleRoot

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
  other than zero: with a zero delay those leaves cannot be spent at all.
  The delay is a `LockValue`, below `2 ^ 31`, so bit 31 (which turns the
  opcode into a no-op) is clear.

  Checked claims:
  * `toLocal_eq_core`: the output is the tree of the four leaves written
    with `Frag` and `Tail` constructors and explicit length proofs.
  * The block generates `toLocal.spend`, `toLocal.spend_eccDisabled`,
    `toLocal.spend_of_eval` and `toLocal.witness_sound`.
    `Examples/PqToLocalSpend.lean` reads them leaf by leaf: the script
    lengths and `ToLocal.spend_iff`, which lists who can spend.
-/

namespace LeanScript.Examples

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript.Pq

/-- The `to_local` output: a delay leaf and a revocation leaf in each kind,
the ECC leaves under one branch and the hybrid leaves under the other. -/
merkleroot toLocal (delayed revocation : P521Key) (pqDelayed pqRevocation : ShrincsKey)
    (delay : LockValue) (revHash : Hash256) where
  | ecc    delay_ecc     => sig delayed, older delay
  | ecc    revoke_ecc    => sig revocation
  | hybrid delay_hybrid  => sig delayed, sig pqDelayed, older delay
  | hybrid revoke_hybrid => sig revocation, sha256Unsized revHash, sig pqRevocation

/-- The `to_local` output is the hand-written core term: the four leaves
written with `Frag` and `Tail` constructors and explicit length proofs, the
ECC leaves under one branch and the PQC leaves under the other. -/
theorem toLocal_eq_core (delayed revocation : P521Key) (pqDelayed pqRevocation : ShrincsKey)
    (delay : LockValue) (revHash : Hash256) :
    toLocal delayed revocation pqDelayed pqRevocation delay revHash =
      ⟨.branch
        (.branch
          (.leaf ⟨.ecc, [Frag.p521 delayed.val delayed.property],
            Tail.lock true delay.val delay.isLt⟩)
          (.leaf ⟨.ecc, [], Tail.p521 revocation.val revocation.property⟩))
        (.branch
          (.leaf ⟨.pqc, [Frag.p521 delayed.val delayed.property,
              Frag.shrincs pqDelayed.val pqDelayed.property],
            Tail.lock true delay.val delay.isLt⟩)
          (.leaf ⟨.pqc, [Frag.p521 revocation.val revocation.property,
              Frag.hashVerify .sha256 revHash.val (by rw [revHash.property]; omega)],
            Tail.shrincs pqRevocation.val pqRevocation.property⟩))⟩ := rfl

end LeanScript.Examples
