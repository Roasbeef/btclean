import LeanScript
import Tests.LeanScript

/-!
  # The post-quantum base layer through its spend rule

  Every `#guard` runs when the file is elaborated. The base layer is a
  proposal with no BIP text (`BtcLean/Script/Pq/README.md`), so there are no
  external vectors: these runs check that the definitions execute and agree
  with each other, not that they match an implementation.

  The two verification parameters are toy functions, since the rule takes
  verification as a parameter: a signature is a hash of the key and the
  message, so a check passes only for the right key on the right signature
  hash. With them the funding output and the `to_local` output of the
  channel examples are compiled, signed through the signing interface,
  satisfied by the satisfier and spent through `Script.Pq.verifyScript` with
  every consensus flag, which runs the consensus rule and then the
  base-layer rule.

  Covered: each leaf of both outputs; the ECC leaves failing and the PQC
  leaves passing once ECC leaves are disabled; a relative lock time one
  block short; a missing key; a signature made for another leaf; a SHRINCS
  key in an ECC leaf; and the script lengths of the channel specification.
-/

open BtcLean BtcLean.Script _root_.LeanScript _root_.LeanScript.Pq _root_.LeanScript.Examples

namespace Tests.PqBase

set_option linter.hashCommand false

/-- A toy 132-byte signature: the hash of the key and the message, repeated
and cut. -/
def toy521 (key msg : List UInt8) : List UInt8 :=
  ((List.replicate 5 (Sha256.sha256 (key ++ msg))).flatten).take 132

/-- A toy 640-byte signature for the second scheme. It is longer than 520
bytes, so every spend below that carries one is a witness item the consensus
tapscript rule would refuse for its size and the base-layer rule takes. -/
def toyShrincs (key msg : List UInt8) : List UInt8 :=
  (List.replicate 20 (Sha256.sha256 (key ++ msg))).flatten

#guard (toyShrincs [] []).length == 640

/-- The toy verification parameters. -/
def schemes : Script.Pq.SigSchemes :=
  ⟨fun key msg sig => sig == toy521 key msg, fun key msg sig => sig == toyShrincs key msg⟩

/-- A rule with witness version 2 and two arbitrary leaf versions. -/
def rule : Script.Pq.Rule where
  schemes := schemes
  witnessVersion := 2
  eccLeafVersion := 0xc2
  pqcLeafVersion := 0xc4
  eccDisabled := false
  two_le_witnessVersion := by decide
  witnessVersion_le := by decide
  leafVersion_ne := by decide

/-- Signing oracles that hold the listed keys. -/
def signers (holds : List (List UInt8)) : Signers :=
  ⟨fun key msg => if holds.contains key then some (toy521 key msg) else none,
    fun key msg => if holds.contains key then some (toyShrincs key msg) else none⟩

/-- The spend of an output by the one-input test transaction. -/
def spend (rule : Script.Pq.Rule) (d : Pq.Output) (sequence lockTime : String) :
    Option (SpendContext × List UInt8) := do
  let spk := d.scriptPubKey rule
  let tx ← Tests.Taproot.txOfHex? (Tests.LeanScriptExamples.txHex sequence lockTime)
  if h : spk.length < 2 ^ 64 then
    pure (⟨[⟨100000, ⟨⟨spk, h⟩⟩⟩], 0, tx⟩, spk)
  else none

/-- Spend leaf `i` of an output through `Script.Pq.verifyScript` with every
consensus flag, with the satisfier's stack from oracle-signed material.
`none` when the satisfier fails. -/
def run (rule : Script.Pq.Rule) (d : Pq.Output) (i : Nat) (holds preimages : List (List UInt8))
    (sequence lockTime : String) : Option Bool := do
  let (l, proof) ← (d.proofs rule)[i]?
  let (ctx, spk) ← spend rule d sequence lockTime
  let m := Output.signedMaterial rule ctx l (signers holds) preimages
  let stack ← l.satisfy (Output.leafEnv rule ctx l) m
  pure (match Script.Pq.verifyScript rule Flags.all ctx [] spk (Output.witness stack l proof) with
    | .ok () => true
    | .error _ => false)

/-- Spend leaf `i` with a single signature item for `key` made over leaf
`j`'s signature hash. -/
def runCross (rule : Script.Pq.Rule) (d : Pq.Output) (i j : Nat) (key : List UInt8)
    (sequence lockTime : String) : Option Bool := do
  let (l, proof) ← (d.proofs rule)[i]?
  let (l', _) ← (d.proofs rule)[j]?
  let (ctx, spk) ← spend rule d sequence lockTime
  let item ← (Output.signedMaterial rule ctx l' (signers [key]) []).signature key
  pure (match Script.Pq.verifyScript rule Flags.all ctx [] spk (Output.witness [item] l proof) with
    | .ok () => true
    | .error _ => false)

/-! ## The funding output -/

/-- The aggregate P-521 key. -/
def pAgg : P521Key := ⟨List.replicate 66 2, by decide⟩
/-- The first party's SHRINCS key. -/
def pq1 : ShrincsKey := ⟨List.replicate 48 3, by decide⟩
/-- The second party's SHRINCS key. -/
def pq2 : ShrincsKey := ⟨List.replicate 48 4, by decide⟩

/-- The funding output over the test keys. -/
def fundingOut : Pq.Output := funding pAgg pq1 pq2

#guard (fundingEcc pAgg pq1 pq2).script.length == 68
#guard (fundingHybrid pAgg pq1 pq2).script.length == 168
#guard (fundingOut.scriptPubKey rule).length == 34
#guard (fundingOut.proofs rule).map (·.2.length) == [33, 33]

#guard run rule fundingOut 0 [pAgg.val] [] "feffffff" "00000000" == some true
#guard run rule fundingOut 1 [pAgg.val, pq1.val, pq2.val] [] "feffffff" "00000000" == some true
-- A missing SHRINCS key: the satisfier has nothing to offer.
#guard run rule fundingOut 1 [pAgg.val, pq1.val] [] "feffffff" "00000000" == none
-- With ECC leaves disabled the ECC leaf fails and the hybrid leaf passes.
#guard run rule.disableEcc fundingOut 0 [pAgg.val] [] "feffffff" "00000000" == some false
#guard run rule.disableEcc fundingOut 1 [pAgg.val, pq1.val, pq2.val] [] "feffffff" "00000000" ==
  some true

/-! ## `to_local` -/

/-- A `to_local` output with a delay of 144 blocks. -/
def toLocalParams : ToLocal where
  delayedKey := ⟨List.replicate 66 5, by decide⟩
  revocationKey := ⟨List.replicate 66 6, by decide⟩
  pqDelayedKey := ⟨List.replicate 48 7, by decide⟩
  pqRevocationKey := ⟨List.replicate 48 8, by decide⟩
  commitmentHash := ⟨Sha256.sha256 [1, 2, 3], Sha256.sha256_length _⟩
  delay := 144

/-- Every key of the `to_local` output. -/
def toLocalKeys : List (List UInt8) :=
  [toLocalParams.delayedKey.val, toLocalParams.revocationKey.val, toLocalParams.pqDelayedKey.val,
    toLocalParams.pqRevocationKey.val]

#guard toLocalParams.delayEcc.script.length == 72
#guard toLocalParams.revokeEcc.script.length == 68
#guard toLocalParams.delayHybrid.script.length == 122
#guard toLocalParams.revokeHybrid.script.length == 153
#guard (toLocalParams.output.proofs rule).map (·.2.length) == [65, 65, 65, 65]

-- The leaves in proof order: delay ECC, revoke ECC, delay hybrid, revoke hybrid.
#guard run rule toLocalParams.output 0 toLocalKeys [] "90000000" "00000000" == some true
#guard run rule toLocalParams.output 1 toLocalKeys [] "feffffff" "00000000" == some true
#guard run rule toLocalParams.output 2 toLocalKeys [] "90000000" "00000000" == some true
#guard run rule toLocalParams.output 3 toLocalKeys [[1, 2, 3]] "feffffff" "00000000" == some true
-- One block short of the delay.
#guard run rule toLocalParams.output 0 toLocalKeys [] "8f000000" "00000000" == none
#guard run rule toLocalParams.output 2 toLocalKeys [] "8f000000" "00000000" == none
-- The revocation needs the preimage of the per-commitment hash.
#guard run rule toLocalParams.output 3 toLocalKeys [[1, 2, 4]] "feffffff" "00000000" == none
-- ECC leaves disabled.
#guard run rule.disableEcc toLocalParams.output 0 toLocalKeys [] "90000000" "00000000" == some false
#guard run rule.disableEcc toLocalParams.output 1 toLocalKeys [] "feffffff" "00000000" == some false
#guard run rule.disableEcc toLocalParams.output 2 toLocalKeys [] "90000000" "00000000" == some true
#guard run rule.disableEcc toLocalParams.output 3 toLocalKeys [[1, 2, 3]] "feffffff" "00000000" ==
  some true
-- The delayed key's signature over the ECC delay leaf spends that leaf. The
-- same key's signature over the hybrid delay leaf does not: the signature
-- hash commits to the leaf.
#guard runCross rule toLocalParams.output 0 0 toLocalParams.delayedKey.val "90000000" "00000000" ==
  some true
#guard runCross rule toLocalParams.output 0 2 toLocalParams.delayedKey.val "90000000" "00000000" ==
  some false

/-! ## A SHRINCS key in an ECC leaf -/

/-- An ECC leaf whose only check names a 48-byte key. -/
def shrincsInEcc : Pq.Output := ⟨.leaf ⟨.ecc, [], Tail.shrincs pq1.val pq1.property⟩⟩

/-- The same script in a PQC leaf. -/
def shrincsInPqc : Pq.Output := ⟨.leaf ⟨.pqc, [], Tail.shrincs pq1.val pq1.property⟩⟩

-- The satisfier finds no acceptable item in the ECC leaf, and has one in the PQC leaf.
#guard run rule shrincsInEcc 0 [pq1.val] [] "feffffff" "00000000" == none
#guard run rule shrincsInPqc 0 [pq1.val] [] "feffffff" "00000000" == some true

end Tests.PqBase
