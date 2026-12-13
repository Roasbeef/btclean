import LeanScript.Examples.PqOfferedHtlcSpend

/-!
  # Example: an offered HTLC taken without the offerer shows the preimage

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`), and so is the channel that uses it.
  Nothing here says the channel is secure.

  `Examples/PqOfferedHtlcSpend.lean` lists the six ways an offered HTLC
  output is spent. A node that forwards a payment relies on one consequence
  of that list: of the six leaves, the two revocation leaves check the
  revocation key, the two timeout leaves check the local HTLC key, and the
  two success leaves check a 32-byte preimage of the payment hash. So a
  spend that carries no signature under the revocation key and none under
  the local HTLC key went through a success leaf, and its witness holds
  the preimage. This module states that as a theorem. It is the worked
  property of the book's chapter 9 (`LeanScript/docs/09-post-quantum-outputs.md`).

  The statement is about what an accepted witness contains. It does not say
  that only the holder of a key can produce an item accepted under it: the
  signature verification functions are parameters of the rule and
  unforgeability is not assumed.

  Checked claims:
  * `OfferedHtlc.preimage_or_signed`: under the output's binding
    hypothesis, an accepted spend holds a 32-byte SHA-256 preimage of the
    payment hash in its witness, or an item accepted under the revocation
    key, or an item accepted under the local HTLC key.
  * `OfferedHtlc.preimage_of_not_signed`: an accepted spend with no item
    accepted under the revocation key and none under the local HTLC key
    holds the preimage.
-/

namespace LeanScript.Examples

open BtcLean BtcLean.Script BtcLean.Script.Pq LeanScript.Pq

namespace OfferedHtlc

variable (p : OfferedHtlc)

/-- The witness holds a 32-byte SHA-256 preimage of the payment hash. -/
def RevealsPreimage (wit : List (List UInt8)) : Prop :=
  ∃ x ∈ wit, x.length = 32 ∧ Sha256.sha256 x = p.paymentHash.val

/-- The witness holds a non-empty item that the spend accepts as a signature
under the key, in the signature check of one of the output's leaves. -/
def SignedBy (rule : Rule) (ctx : SpendContext) (wit : List (List UInt8)) (key : List UInt8) :
    Prop :=
  ∃ l ∈ p.output.leaves, ∃ s ∈ wit, s ≠ [] ∧ (Output.leafEnv rule ctx l).sigOk s key = true

/-- **An accepted spend shows the preimage or holds an item accepted under
the revocation key or the local HTLC key.** Under the output's binding hypothesis, with
CLTV and CSV active, the witness of every spend the base-layer rule accepts
for an offered HTLC output's root holds a 32-byte SHA-256 preimage of the
payment hash, or an item accepted under the revocation key, or an item
accepted under the local HTLC key. -/
theorem preimage_or_signed (rule : Rule) (hbind : p.output.Binding rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {wit : List (List UInt8)}
    (h : verifyOutput rule flags ctx wit (p.output.root rule) = .ok ()) :
    p.RevealsPreimage wit ∨ p.SignedBy rule ctx wit p.revocationKey.val ∨
      p.SignedBy rule ctx wit p.localHtlcKey.val := by
  rcases p.spend rule hbind hcltv hcsv ctx h with
    ⟨-, proof, sig, hmem, rfl, n, k⟩ | ⟨-, proof, s0, s1, hmem, rfl, n0, k0, -⟩ |
    ⟨-, proof, s, x, hmem, rfl, -, -, hx, hd⟩ | ⟨proof, s0, x, s1, hmem, rfl, n0, k0, -⟩ |
    ⟨proof, s0, s1, s2, s3, hmem, rfl, n0, k0, -⟩ |
    ⟨proof, s0, s1, x, hmem, rfl, -, -, -, -, hx, hd⟩
  · exact .inr (.inl ⟨_, Output.mem_leaves_of_mem_proofs hmem, sig, by simp, n, k⟩)
  · exact .inr (.inr ⟨_, Output.mem_leaves_of_mem_proofs hmem, s0, by simp, n0, k0⟩)
  · exact .inl ⟨x, by simp, hx, hd⟩
  · exact .inr (.inl ⟨_, Output.mem_leaves_of_mem_proofs hmem, s0, by simp, n0, k0⟩)
  · exact .inr (.inr ⟨_, Output.mem_leaves_of_mem_proofs hmem, s0, by simp, n0, k0⟩)
  · exact .inl ⟨x, by simp, hx, hd⟩

/-- **An offered HTLC taken without the revocation key and the local HTLC
key shows the preimage.** Under the hypotheses of `preimage_or_signed`, an
accepted spend whose witness holds no item accepted under the revocation
key and none accepted under the local HTLC key holds a 32-byte SHA-256
preimage of the payment hash in its witness. -/
theorem preimage_of_not_signed (rule : Rule) (hbind : p.output.Binding rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {wit : List (List UInt8)}
    (h : verifyOutput rule flags ctx wit (p.output.root rule) = .ok ())
    (hrev : ¬ p.SignedBy rule ctx wit p.revocationKey.val)
    (hlocal : ¬ p.SignedBy rule ctx wit p.localHtlcKey.val) : p.RevealsPreimage wit := by
  rcases p.preimage_or_signed rule hbind hcltv hcsv ctx h with hpre | hsig | hsig
  · exact hpre
  · exact absurd hsig hrev
  · exact absurd hsig hlocal

end OfferedHtlc

end LeanScript.Examples
