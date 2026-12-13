import LeanScript
import Tests.LeanScriptSurface
import Tests.PqSurface

/-!
  # The samples of the book's chapter on post-quantum outputs

  `LeanScript/docs/09-post-quantum-outputs.md` quotes this file, the
  examples under `LeanScript/Examples/Pq*.lean` and `Tests/PqSurface.lean`.
  Every sample the chapter shows that is not in one of those files is here,
  so each one is elaborated by `lake build`, and every `#guard` and
  `#guard_msgs` runs when the file is elaborated. The base layer is a
  proposal with no BIP text (`BtcLean/Script/Pq/README.md`): the runs check
  that the definitions execute and agree with each other, with the toy
  verification functions of `Tests/PqBase.lean`, and nothing more.

  Covered: the bytes of the funding scripts and of the output script; the
  shape of the witness a generated `witness` function builds; the generated
  spend theorem with its statement written out; a spend of the funding output
  assembled as a transaction input and checked through
  `Script.Pq.verifyScript`; the generated `witness_sound` theorem applied
  to the funding output; and a requirement word added outside the library
  and used in a `merkleroot` block.
-/

open BtcLean BtcLean.Serialize BtcLean.Script _root_.LeanScript _root_.LeanScript.Pq
  _root_.LeanScript.Examples

namespace LeanScript.Pq.Verify

/-- A requirement word added outside the library: a 32-byte preimage whose
HASH160 is a 20-byte digest, the hash lock of BOLT 3's HTLC scripts. It is
the library's sized hash lock at a hash function the vocabulary does not
name, so it carries that fragment's proof. -/
def hash160 {kind : Script.Pq.LeafKind} (digest : Bytes 20) : Verify kind :=
  Frag.hashLock .hash160 digest.val digest.property

end LeanScript.Pq.Verify

namespace Tests.PqBook

open Tests.PqBase Tests.PqSurface

set_option linter.hashCommand false

/-! ## The bytes of the funding output -/

-- `funding_ecc`: a 66-byte push, the key, `OP_CHECKSIG`.
#guard (fundingEcc pAgg pq1 pq2).script == [0x42] ++ pAgg.val ++ [0xac]
-- `funding_hybrid`: each key is pushed and checked; `0xad` is `OP_CHECKSIGVERIFY`.
#guard (fundingHybrid pAgg pq1 pq2).script ==
  [0x42] ++ pAgg.val ++ [0xad, 0x30] ++ pq1.val ++ [0xad, 0x30] ++ pq2.val ++ [0xac]
-- The output script: the witness version (`OP_2` under the test rule), a 32-byte push, the root.
#guard fundingOut.scriptPubKey rule == [0x52, 0x20] ++ fundingOut.root rule
#guard (fundingOut.root rule).length == 32
-- The root depends on the rule's leaf versions and not on whether ECC leaves are disabled.
#guard fundingOut.root rule.disableEcc == fundingOut.root rule

/-! ## The witness of a branch -/

/-- The witness the generated function builds for a branch of the funding
output, in the one-input test transaction, with oracles that hold the
listed keys. -/
def fundingWitness (br : funding.Branch) (holds : List (List UInt8)) :
    Option (List (List UInt8)) := do
  let (ctx, _) ← spend rule fundingOut "feffffff" "00000000"
  funding.witness pAgg pq1 pq2 rule br ctx (signers holds) []

-- The ECC branch: one P-521 signature, the script, the proof.
#guard (fundingWitness .funding_ecc [pAgg.val]).map (·.map List.length) == some [132, 68, 33]
-- The hybrid branch: the SHRINCS items for `pq2` and `pq1` (a toy 640-byte signature and the
-- hash-type byte), the P-521 signature, the script, the proof.
#guard (fundingWitness .funding_hybrid [pAgg.val, pq1.val, pq2.val]).map (·.map List.length) ==
  some [641, 641, 132, 168, 33]
-- The proof is the leaf version and one sibling hash.
#guard ((fundingWitness .funding_ecc [pAgg.val]).bind (·.getLast?)).map (·.take 1) ==
  some [rule.eccLeafVersion]

/-- The generated spend theorem of the funding output, with its statement
written out. -/
example (rule : Script.Pq.Rule) (hbind : (funding pAgg pq1 pq2).Binding rule) {flags : Flags}
    (hcltv : flags.checkLockTimeVerify = true) (hcsv : flags.checkSequenceVerify = true)
    (ctx : SpendContext) {wit : List (List UInt8)}
    (h : Script.Pq.verifyOutput rule flags ctx wit ((funding pAgg pq1 pq2).root rule) = .ok ()) :
    ∃ br proof stack,
      (funding.branch pAgg pq1 pq2 br, proof) ∈ (funding pAgg pq1 pq2).proofs rule ∧
      wit = Output.witness stack (funding.branch pAgg pq1 pq2 br) proof ∧
      ¬ ((funding.branch pAgg pq1 pq2 br).kind = .ecc ∧ rule.eccDisabled = true) ∧
      (funding.branch pAgg pq1 pq2 br).Eval
        (Output.leafEnv rule ctx (funding.branch pAgg pq1 pq2 br)) stack :=
  funding.spend rule hbind hcltv hcsv ctx h

/-- The generated `witness_sound` for the funding output's hybrid branch:
the witness the function returns is accepted. The leaf is a PQC leaf, so
the side condition on disabled ECC leaves is closed by computation; the
room on the stack stays a hypothesis about the witness's length. -/
example (rule : Script.Pq.Rule) {flags : Flags} (hcltv : flags.checkLockTimeVerify = true)
    (hcsv : flags.checkSequenceVerify = true) (hsize : ShrincsItemSize rule)
    {ctx : SpendContext} {signers : Signers} {wit : List (List UInt8)}
    (hw : funding.witness pAgg pq1 pq2 rule .funding_hybrid ctx signers [] = some wit)
    (hroom : wit.length + (fundingHybrid pAgg pq1 pq2).peak ≤ 1002) :
    Script.Pq.verifyOutput rule flags ctx wit ((funding pAgg pq1 pq2).root rule) = .ok () :=
  funding.witness_sound rule hcltv hcsv hsize hw (by simp [funding.branch]) hroom

/-! ## A spend as a transaction input -/

/-- The transaction output paying 100,000 satoshis to the funding output. -/
def fundingTxOut (rule : Script.Pq.Rule) : Option TxOut :=
  (CountedList.ofList? (fundingOut.scriptPubKey rule)).map fun code => ⟨100000, ⟨code⟩⟩

/-- The plan of an input that spends the funding output through a named
branch: the outpoint, the sequence, the spent output, and the generated
witness function as the witness producer. -/
def fundingPlan (rule : Script.Pq.Rule) (br : funding.Branch) (holds : List (List UInt8)) :
    Option InputPlan := do
  let out ← fundingTxOut rule
  pure ⟨Tests.LeanScriptSurface.theOutpoint, 0xfffffffe, out,
    fun ctx => funding.witness pAgg pq1 pq2 rule br ctx (signers holds) []⟩

/-- Assemble a version 2 transaction that spends the funding output through
a branch to one payout, and check its input through `Script.Pq.verifyScript`
with every consensus flag. `none` when no witness is built. -/
def closeBy (rule : Script.Pq.Rule) (br : funding.Branch) (holds : List (List UInt8)) :
    Option Bool := do
  let plan ← fundingPlan rule br holds
  let tx ← assemble 2 0 [plan] [Tests.LeanScriptSurface.payout]
  pure (match Script.Pq.verifyScript rule Flags.all ⟨[plan.spent], 0, tx⟩ []
      plan.spent.scriptPubKey.code.val (tx.inputWitness 0) with
    | .ok () => true
    | .error _ => false)

#guard closeBy rule .funding_ecc [pAgg.val] == some true
#guard closeBy rule .funding_hybrid [pAgg.val, pq1.val, pq2.val] == some true
-- One party's SHRINCS key is missing: no witness, so no transaction.
#guard closeBy rule .funding_hybrid [pAgg.val, pq1.val] == none
-- ECC leaves disabled: the assembled ECC spend is refused and the hybrid spend is taken.
#guard closeBy rule.disableEcc .funding_ecc [pAgg.val] == some false
#guard closeBy rule.disableEcc .funding_hybrid [pAgg.val, pq1.val, pq2.val] == some true

/-! ## A requirement word added outside the library -/

/-- An HTLC success leaf with BOLT 3's 160-bit hash lock, written with the
`hash160` word defined at the top of this file. -/
merkleroot legacySuccess (remote : P521Key) (paymentHash160 : Bytes 20) where
  | ecc success => hash160 paymentHash160, sig remote

/--
info: success (ECC leaf): reveal the HASH160 preimage of paymentHash160; remote signs
-/
#guard_msgs in
#explain legacySuccess

/--
info: leaf success (ECC): OP_SIZE <0x20> OP_EQUALVERIFY OP_HASH160 <paymentHash160> OP_EQUAL OP_VERIFY <remote> OP_CHECKSIG
-/
#guard_msgs in
#script legacySuccess

/-- The leaf is the core term, by `rfl`. -/
example (remote : P521Key) (h : Bytes 20) :
    legacySuccess.branch remote h .success =
      ⟨.ecc, [Frag.hashLock .hash160 h.val h.property], Tail.p521 remote.val remote.property⟩ :=
  rfl

/-- What the leaf accepts, read with the library's lemma for the fragment
the word stands for: a signature item accepted under the key, then a
32-byte item whose HASH160 is the digest. -/
example (remote : P521Key) (h : Bytes 20) {env : Env} {w : List (List UInt8)} :
    (legacySuccess.branch remote h .success).Eval env w ↔
      ∃ x sig, w = [x, sig] ∧ x.length = 32 ∧ Hash160.hash160 x = h.val ∧ sig ≠ [] ∧
        env.sigOk sig remote.val = true := by
  constructor
  · intro hev
    obtain ⟨x, wr, rfl, hx, hd, hev⟩ := Pq.Leaf.eval_hashLock_cons.mp hev
    obtain ⟨sig, rfl, n, k⟩ := Pq.Leaf.eval_sig_nil.mp hev
    exact ⟨x, sig, rfl, hx, hd, n, k⟩
  · rintro ⟨x, sig, rfl, hx, hd, n, k⟩
    exact Pq.Leaf.eval_hashLock_cons.mpr
      ⟨x, _, rfl, hx, hd, Pq.Leaf.eval_sig_nil.mpr ⟨sig, rfl, n, k⟩⟩

/-- The payment preimage of the spends below. -/
def preimage : List UInt8 := List.replicate 32 9

/-- The output over a test key and the HASH160 of the preimage. -/
def legacyOut : Pq.Output :=
  legacySuccess pAgg ⟨Hash160.hash160 preimage, Hash160.hash160_length _⟩

/-- Spend the output with the listed preimages. -/
def spendLegacy (preimages : List (List UInt8)) : Option Bool :=
  spendBy rule legacyOut
    (fun ctx => legacySuccess.witness pAgg ⟨Hash160.hash160 preimage, Hash160.hash160_length _⟩
      rule .success ctx (signers [pAgg.val]) preimages)
    "feffffff" "00000000"

#guard spendLegacy [preimage] == some true
#guard spendLegacy [List.replicate 32 8] == none

end Tests.PqBook
