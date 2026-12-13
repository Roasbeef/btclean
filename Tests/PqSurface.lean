import LeanScript
import Tests.PqBase

/-!
  # The `merkleroot` surface syntax

  Every `#guard` and `#guard_msgs` runs when the file is elaborated. The
  base layer is a proposal with no BIP text
  (`BtcLean/Script/Pq/README.md`), so there are no external vectors: these
  runs check that the surface syntax elaborates to the core terms, that the
  generated names exist with the stated types, and that the witness each
  generated `witness` function builds is taken or refused by
  `Script.Pq.verifyScript` with every consensus flag. A `none` result means
  the witness function built no witness, so the rule was not run. The verification
  parameters are the toy functions of `Tests/PqBase.lean`.

  Covered: every requirement word in both positions; the three kind words;
  the generated declarations; `#explain` and `#script`; a spend through
  each named branch of the funding, `to_local` and offered HTLC outputs;
  spends the rule refuses (ECC leaves disabled, a wrong preimage or one of
  the wrong size put in a built witness) and spends for which no witness
  is built (a relative lock time one block short, a missing key, a wrong
  preimage);
  and the errors the command reports.
-/

open BtcLean BtcLean.Script _root_.LeanScript _root_.LeanScript.Pq _root_.LeanScript.Examples

namespace Tests.PqSurface

open Tests.PqBase

set_option linter.hashCommand false

/-! ## Elaboration: every word, in both positions -/

/-- An output that uses every requirement word and every kind word. -/
merkleroot vocabulary (k : P521Key) (q : ShrincsKey) (n : LockValue) (h : Hash256) where
  | ecc    verify_words => older n, after n, sha256 h, hash256 h, sha256Unsized h,
      hash256Unsized h, sig k
  | ecc    older_last   => sig k, older n
  | ecc    after_last   => sig k, after n
  | ecc    sha_last     => sig k, sha256 h
  | pqc    hash_last    => sig q, hash256 h
  | pqc    shrincs_only => sig q
  | hybrid both         => sig k, sig q

/-- The elaborated leaves are the core terms, by `rfl`. -/
example (k : P521Key) (q : ShrincsKey) (n : LockValue) (h : Hash256) :
    vocabulary.branch k q n h .verify_words =
      ⟨.ecc, [Frag.lock true n.val n.isLt, Frag.lock false n.val n.isLt,
          Frag.hashLock .sha256 h.val h.property, Frag.hashLock .hash256 h.val h.property,
          Frag.hashVerify .sha256 h.val (by rw [h.property]; decide),
          Frag.hashVerify .hash256 h.val (by rw [h.property]; decide)],
        Tail.p521 k.val k.property⟩ := rfl

example (k : P521Key) (q : ShrincsKey) (n : LockValue) (h : Hash256) :
    vocabulary.branch k q n h .older_last =
      ⟨.ecc, [Frag.p521 k.val k.property], Tail.lock true n.val n.isLt⟩ := rfl

example (k : P521Key) (q : ShrincsKey) (n : LockValue) (h : Hash256) :
    vocabulary.branch k q n h .after_last =
      ⟨.ecc, [Frag.p521 k.val k.property], Tail.lock false n.val n.isLt⟩ := rfl

example (k : P521Key) (q : ShrincsKey) (n : LockValue) (h : Hash256) :
    vocabulary.branch k q n h .hash_last =
      ⟨.pqc, [Frag.shrincs q.val q.property], Tail.hashLock .hash256 h.val h.property⟩ := rfl

example (k : P521Key) (q : ShrincsKey) (n : LockValue) (h : Hash256) :
    vocabulary.branch k q n h .both =
      ⟨.pqc, [Frag.p521 k.val k.property], Tail.shrincs q.val q.property⟩ :=
  rfl

/-! ## Generated names -/

example : Type := vocabulary.Branch
example (k : P521Key) (q : ShrincsKey) (n : LockValue) (h : Hash256) :
    vocabulary.Branch → Pq.Leaf := vocabulary.branch k q n h
example (k : P521Key) (q : ShrincsKey) (n : LockValue) (h : Hash256) : Pq.Output :=
  vocabulary k q n h
example (k : P521Key) (q : ShrincsKey) (n : LockValue) (h : Hash256) :
    vocabulary k q n h =
      Pq.Output.ofBranches (vocabulary.branch k q n h) .verify_words
        [.older_last, .after_last, .sha_last, .hash_last, .shrincs_only, .both] := rfl
example (br : vocabulary.Branch) :
    br ∈ [.verify_words, .older_last, .after_last, .sha_last, .hash_last, .shrincs_only, .both] :=
  vocabulary.mem_branches br
example (k : P521Key) (q : ShrincsKey) (n : LockValue) (h : Hash256) :
    Script.Pq.Rule → vocabulary.Branch → SpendContext → Signers → List (List UInt8) →
      Option (List (List UInt8)) := vocabulary.witness k q n h

/-- The generated spend theorem has the stated form. -/
example (k : P521Key) (q : ShrincsKey) (n : LockValue) (h : Hash256) (rule : Script.Pq.Rule)
    (hbind : (vocabulary k q n h).Binding rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {wit : List (List UInt8)}
    (hv : Script.Pq.verifyOutput rule flags ctx wit ((vocabulary k q n h).root rule) = .ok ()) :
    ∃ br proof stack, (vocabulary.branch k q n h br, proof) ∈ (vocabulary k q n h).proofs rule ∧
      wit = Pq.Output.witness stack (vocabulary.branch k q n h br) proof ∧
      ¬ ((vocabulary.branch k q n h br).kind = .ecc ∧ rule.eccDisabled = true) ∧
      (vocabulary.branch k q n h br).Eval
        (Pq.Output.leafEnv rule ctx (vocabulary.branch k q n h br)) stack :=
  vocabulary.spend rule hbind hcltv hcsv ctx hv

/-- With ECC leaves disabled the generated theorem names a PQC leaf. -/
example (k : P521Key) (q : ShrincsKey) (n : LockValue) (h : Hash256) (rule : Script.Pq.Rule)
    (hdis : rule.eccDisabled = true) (hbind : (vocabulary k q n h).Binding rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {wit : List (List UInt8)}
    (hv : Script.Pq.verifyOutput rule flags ctx wit ((vocabulary k q n h).root rule) = .ok ()) :
    ∃ br, (vocabulary.branch k q n h br).kind = .pqc := by
  obtain ⟨br, -, -, hk, -⟩ := vocabulary.spend_eccDisabled rule hdis hbind hcltv hcsv ctx hv
  exact ⟨br, hk⟩

/-- The generated witness function's results are accepted. -/
example (k : P521Key) (q : ShrincsKey) (n : LockValue) (h : Hash256) (rule : Script.Pq.Rule)
    {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) (hsize : ShrincsItemSize rule)
    {ctx : SpendContext} {signers : Signers} {preimages wit : List (List UInt8)}
    (hw : vocabulary.witness k q n h rule .both ctx signers preimages = some wit)
    (hroom : wit.length + (vocabulary.branch k q n h .both).peak ≤ 1002) :
    Script.Pq.verifyOutput rule flags ctx wit ((vocabulary k q n h).root rule) = .ok () :=
  vocabulary.witness_sound rule hcltv hcsv hsize hw (by simp [vocabulary.branch])
    hroom

/-- The funding output is the branch of its two named leaves. -/
example (pAgg : P521Key) (pq1 pq2 : ShrincsKey) :
    funding pAgg pq1 pq2 =
      ⟨.branch (.leaf (fundingEcc pAgg pq1 pq2))
        (.leaf (fundingHybrid pAgg pq1 pq2))⟩ := rfl

/-! ## Reader views -/

/--
info: funding_ecc (ECC leaf): pAgg signs
funding_hybrid (PQC leaf): pAgg signs; pq1 signs; pq2 signs
-/
#guard_msgs in
#explain funding

/--
info: leaf funding_ecc (ECC): <pAgg> OP_CHECKSIG
leaf funding_hybrid (PQC): <pAgg> OP_CHECKSIGVERIFY <pq1> OP_CHECKSIGVERIFY <pq2> OP_CHECKSIG
-/
#guard_msgs in
#script funding

/--
info: delay_ecc (ECC leaf): delayed signs; the input's relative lock time is at least delay
revoke_ecc (ECC leaf): revocation signs
delay_hybrid (PQC leaf): delayed signs; pqDelayed signs; the input's relative lock time is at least delay
revoke_hybrid (PQC leaf): revocation signs; reveal a SHA-256 preimage of revHash, of any size; pqRevocation signs
-/
#guard_msgs in
#explain toLocal

/--
info: leaf delay_ecc (ECC): <delayed> OP_CHECKSIGVERIFY <delay> OP_CHECKSEQUENCEVERIFY
leaf revoke_ecc (ECC): <revocation> OP_CHECKSIG
leaf delay_hybrid (PQC): <delayed> OP_CHECKSIGVERIFY <pqDelayed> OP_CHECKSIGVERIFY <delay> OP_CHECKSEQUENCEVERIFY
leaf revoke_hybrid (PQC): <revocation> OP_CHECKSIGVERIFY OP_SHA256 <revHash> OP_EQUALVERIFY <pqRevocation> OP_CHECKSIG
-/
#guard_msgs in
#script toLocal

/--
info: revoke_ecc (ECC leaf): revocation signs
timeout_ecc (ECC leaf): localHtlc signs; remoteHtlc signs
success_ecc (ECC leaf): remoteHtlc signs; reveal the SHA-256 preimage of paymentHash
revoke_hybrid (PQC leaf): revocation signs; reveal a SHA-256 preimage of revHash, of any size; remotePqRevocation signs
timeout_hybrid (PQC leaf): localHtlc signs; localPqHtlc signs; remoteHtlc signs; remotePqHtlc signs
success_hybrid (PQC leaf): remoteHtlc signs; remotePqPayment signs; reveal the SHA-256 preimage of paymentHash
-/
#guard_msgs in
#explain offeredHtlc

/--
info: leaf revoke_ecc (ECC): <revocation> OP_CHECKSIG
leaf timeout_ecc (ECC): <localHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIG
leaf success_ecc (ECC): <remoteHtlc> OP_CHECKSIGVERIFY OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <paymentHash> OP_EQUAL
leaf revoke_hybrid (PQC): <revocation> OP_CHECKSIGVERIFY OP_SHA256 <revHash> OP_EQUALVERIFY <remotePqRevocation> OP_CHECKSIG
leaf timeout_hybrid (PQC): <localHtlc> OP_CHECKSIGVERIFY <localPqHtlc> OP_CHECKSIGVERIFY <remoteHtlc> OP_CHECKSIGVERIFY <remotePqHtlc> OP_CHECKSIG
leaf success_hybrid (PQC): <remoteHtlc> OP_CHECKSIGVERIFY <remotePqPayment> OP_CHECKSIGVERIFY OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <paymentHash> OP_EQUAL
-/
#guard_msgs in
#script offeredHtlc

/--
info: verify_words (ECC leaf): the input's relative lock time is at least n; the lock time is at least n; reveal the SHA-256 preimage of h; reveal the HASH256 (double SHA-256) preimage of h; reveal a SHA-256 preimage of h, of any size; reveal a HASH256 (double SHA-256) preimage of h, of any size; k signs
older_last (ECC leaf): k signs; the input's relative lock time is at least n
after_last (ECC leaf): k signs; the lock time is at least n
sha_last (ECC leaf): k signs; reveal the SHA-256 preimage of h
hash_last (PQC leaf): q signs; reveal the HASH256 (double SHA-256) preimage of h
shrincs_only (PQC leaf): q signs
both (PQC leaf): k signs; q signs
-/
#guard_msgs in
#explain vocabulary

/--
info: leaf verify_words (ECC): <n> OP_CHECKSEQUENCEVERIFY OP_DROP <n> OP_CHECKLOCKTIMEVERIFY OP_DROP OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <h> OP_EQUAL OP_VERIFY OP_SIZE <0x20> OP_EQUALVERIFY OP_HASH256 <h> OP_EQUAL OP_VERIFY OP_SHA256 <h> OP_EQUALVERIFY OP_HASH256 <h> OP_EQUALVERIFY <k> OP_CHECKSIG
leaf older_last (ECC): <k> OP_CHECKSIGVERIFY <n> OP_CHECKSEQUENCEVERIFY
leaf after_last (ECC): <k> OP_CHECKSIGVERIFY <n> OP_CHECKLOCKTIMEVERIFY
leaf sha_last (ECC): <k> OP_CHECKSIGVERIFY OP_SIZE <0x20> OP_EQUALVERIFY OP_SHA256 <h> OP_EQUAL
leaf hash_last (PQC): <q> OP_CHECKSIGVERIFY OP_SIZE <0x20> OP_EQUALVERIFY OP_HASH256 <h> OP_EQUAL
leaf shrincs_only (PQC): <q> OP_CHECKSIG
leaf both (PQC): <k> OP_CHECKSIGVERIFY <q> OP_CHECKSIG
-/
#guard_msgs in
#script vocabulary

/-! ## Errors the command reports -/

/--
error: a SHRINCS key cannot be checked in an ECC leaf: an ECC leaf checks P-521 keys only. Write the leaf as `hybrid` or `pqc`.
-/
#guard_msgs in
merkleroot shrincsInEccLeaf (q : ShrincsKey) where
  | ecc only => sig q

/--
error: a hybrid leaf checks at least one P-521 key and at least one SHRINCS key; write `pqc` for a PQC leaf that does not
-/
#guard_msgs in
merkleroot notHybrid (q : ShrincsKey) where
  | hybrid only => sig q

/--
error: `sha256Unsized` cannot end a leaf: it leaves nothing on the stack for the script's result. Put another requirement after it.
-/
#guard_msgs in
merkleroot noResult (k : P521Key) (h : Hash256) where
  | ecc only => sig k, sha256Unsized h

/--
error: a 32-byte key has no signature scheme: `sig` takes a `P521Key` (66 bytes) or a `ShrincsKey` (48 bytes)
-/
#guard_msgs in
merkleroot wrongKey (h : Hash256) where
  | pqc only => sig h

/--
error: an ECC leaf checks P-521 keys only, and this one has a `sig` of a SHRINCS key. Write the leaf as `hybrid` or `pqc`.
-/
#guard_msgs in
merkleroot shrincsByKindArgument (q : ShrincsKey) where
  | ecc only => sig (kind := .pqc) q

/-- error: duplicate branch name twice -/
#guard_msgs in
merkleroot repeated (k : P521Key) where
  | ecc twice => sig k
  | ecc twice => sig k

/-! ## Spends through the generated witness functions -/

/-- Spend an output with the witness a generated `witness` function builds,
through `Script.Pq.verifyScript` with every consensus flag. `none` when the
function returns no witness. -/
def spendBy (rule : Script.Pq.Rule) (d : Pq.Output)
    (wit : SpendContext → Option (List (List UInt8))) (sequence lockTime : String) :
    Option Bool := do
  let (ctx, spk) ← spend rule d sequence lockTime
  let w ← wit ctx
  pure (match Script.Pq.verifyScript rule Flags.all ctx [] spk w with
    | .ok () => true
    | .error _ => false)

/-! ### The funding output -/

/-- Spend the funding output through a named branch with the listed keys. -/
def spendFunding (rule : Script.Pq.Rule) (br : funding.Branch) (holds : List (List UInt8)) :
    Option Bool :=
  spendBy rule fundingOut (fun ctx => funding.witness pAgg pq1 pq2 rule br ctx (signers holds) [])
    "feffffff" "00000000"

#guard spendFunding rule .funding_ecc [pAgg.val] == some true
#guard spendFunding rule .funding_hybrid [pAgg.val, pq1.val, pq2.val] == some true
-- A missing SHRINCS key: no witness.
#guard spendFunding rule .funding_hybrid [pAgg.val, pq1.val] == none
-- ECC leaves disabled: the ECC branch is refused and the hybrid branch is taken.
#guard spendFunding rule.disableEcc .funding_ecc [pAgg.val] == some false
#guard spendFunding rule.disableEcc .funding_hybrid [pAgg.val, pq1.val, pq2.val] == some true

/-! ### `to_local` -/

/-- Spend the `to_local` output through a named branch, with every key. -/
def spendToLocal (rule : Script.Pq.Rule) (br : toLocal.Branch) (preimages : List (List UInt8))
    (sequence : String) : Option Bool :=
  spendBy rule toLocalParams.output
    (fun ctx => toLocal.witness toLocalParams.delayedKey toLocalParams.revocationKey
      toLocalParams.pqDelayedKey toLocalParams.pqRevocationKey toLocalParams.delay
      toLocalParams.commitmentHash rule br ctx (signers toLocalKeys) preimages)
    sequence "00000000"

#guard spendToLocal rule .delay_ecc [] "90000000" == some true
#guard spendToLocal rule .revoke_ecc [] "feffffff" == some true
#guard spendToLocal rule .delay_hybrid [] "90000000" == some true
#guard spendToLocal rule .revoke_hybrid [[1, 2, 3]] "feffffff" == some true
-- One block short of the delay.
#guard spendToLocal rule .delay_ecc [] "8f000000" == none
#guard spendToLocal rule .delay_hybrid [] "8f000000" == none
-- A wrong preimage of the per-commitment hash.
#guard spendToLocal rule .revoke_hybrid [[1, 2, 4]] "feffffff" == none
-- ECC leaves disabled.
#guard spendToLocal rule.disableEcc .delay_ecc [] "90000000" == some false
#guard spendToLocal rule.disableEcc .revoke_ecc [] "feffffff" == some false
#guard spendToLocal rule.disableEcc .delay_hybrid [] "90000000" == some true
#guard spendToLocal rule.disableEcc .revoke_hybrid [[1, 2, 3]] "feffffff" == some true

/-! ### The offered HTLC output -/

/-- A 32-byte payment preimage. -/
def paymentPreimage : List UInt8 := List.replicate 32 9

/-- An offered HTLC output over test keys. -/
def htlc : OfferedHtlc where
  localHtlcKey := ⟨List.replicate 66 10, by decide⟩
  remoteHtlcKey := ⟨List.replicate 66 11, by decide⟩
  revocationKey := ⟨List.replicate 66 12, by decide⟩
  localPqHtlcKey := ⟨List.replicate 48 13, by decide⟩
  remotePqHtlcKey := ⟨List.replicate 48 14, by decide⟩
  remotePqPaymentKey := ⟨List.replicate 48 15, by decide⟩
  remotePqRevocationKey := ⟨List.replicate 48 16, by decide⟩
  paymentHash := ⟨Sha256.sha256 paymentPreimage, Sha256.sha256_length _⟩
  commitmentHash := ⟨Sha256.sha256 [1, 2, 3], Sha256.sha256_length _⟩

/-- Every key of the offered HTLC output. -/
def htlcKeys : List (List UInt8) :=
  [htlc.localHtlcKey.val, htlc.remoteHtlcKey.val, htlc.revocationKey.val, htlc.localPqHtlcKey.val,
    htlc.remotePqHtlcKey.val, htlc.remotePqPaymentKey.val, htlc.remotePqRevocationKey.val]

/-- Spend the offered HTLC output through a named branch with the listed
keys and preimages. -/
def spendHtlc (rule : Script.Pq.Rule) (br : offeredHtlc.Branch)
    (holds preimages : List (List UInt8)) : Option Bool :=
  spendBy rule htlc.output
    (fun ctx => offeredHtlc.witness htlc.localHtlcKey htlc.remoteHtlcKey htlc.revocationKey
      htlc.localPqHtlcKey htlc.remotePqHtlcKey htlc.remotePqPaymentKey htlc.remotePqRevocationKey
      htlc.paymentHash htlc.commitmentHash rule br ctx (signers holds) preimages)
    "feffffff" "00000000"

#guard htlc.timeoutEcc.script.length == 136
#guard htlc.successEcc.script.length == 107
#guard htlc.revokeEcc.script.length == 68
#guard htlc.timeoutHybrid.script.length == 236
#guard htlc.successHybrid.script.length == 157
#guard htlc.revokeHybrid.script.length == 153
-- The revocation leaves are at depth 2 and the others at depth 3.
#guard (htlc.output.proofs rule).map (·.2.length) == [65, 97, 97, 65, 97, 97]

#guard spendHtlc rule .revoke_ecc htlcKeys [] == some true
#guard spendHtlc rule .timeout_ecc htlcKeys [] == some true
#guard spendHtlc rule .success_ecc htlcKeys [paymentPreimage] == some true
#guard spendHtlc rule .revoke_hybrid htlcKeys [[1, 2, 3]] == some true
#guard spendHtlc rule .timeout_hybrid htlcKeys [] == some true
#guard spendHtlc rule .success_hybrid htlcKeys [paymentPreimage] == some true
-- The success leaves need the payment preimage.
#guard spendHtlc rule .success_ecc htlcKeys [] == none
#guard spendHtlc rule .success_hybrid htlcKeys [[1, 2, 3]] == none
-- The timeout leaves need both parties: the local keys alone are not enough.
#guard spendHtlc rule .timeout_ecc [htlc.localHtlcKey.val] [] == none
#guard spendHtlc rule .timeout_hybrid
  [htlc.localHtlcKey.val, htlc.localPqHtlcKey.val, htlc.remoteHtlcKey.val] [] == none
-- ECC leaves disabled: the ECC branches are refused and the hybrid branches are taken.
#guard spendHtlc rule.disableEcc .revoke_ecc htlcKeys [] == some false
#guard spendHtlc rule.disableEcc .timeout_ecc htlcKeys [] == some false
#guard spendHtlc rule.disableEcc .success_ecc htlcKeys [paymentPreimage] == some false
#guard spendHtlc rule.disableEcc .revoke_hybrid htlcKeys [[1, 2, 3]] == some true
#guard spendHtlc rule.disableEcc .timeout_hybrid htlcKeys [] == some true
#guard spendHtlc rule.disableEcc .success_hybrid htlcKeys [paymentPreimage] == some true

/-- The success leaf's witness with the preimage replaced by another item,
spent through the rule. -/
def spendSuccessWith (item : List UInt8) : Option Bool :=
  spendBy rule htlc.output
    (fun ctx => do
      let w ← offeredHtlc.witness htlc.localHtlcKey htlc.remoteHtlcKey htlc.revocationKey
        htlc.localPqHtlcKey htlc.remotePqHtlcKey htlc.remotePqPaymentKey
        htlc.remotePqRevocationKey htlc.paymentHash htlc.commitmentHash rule .success_ecc ctx
        (signers htlcKeys) [paymentPreimage]
      pure (item :: w.drop 1))
    "feffffff" "00000000"

-- The preimage itself is taken; a wrong 32-byte item and an item of another size are refused.
#guard spendSuccessWith paymentPreimage == some true
#guard spendSuccessWith (List.replicate 32 8) == some false
#guard spendSuccessWith (List.replicate 31 9) == some false

end Tests.PqSurface
