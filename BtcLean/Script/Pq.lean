import BtcLean.Script.Pq.LeafKind
import BtcLean.Script.Pq.SigScheme
import BtcLean.Script.Pq.SigSchemes
import BtcLean.Script.Pq.Rule
import BtcLean.Script.Pq.MerkleProof
import BtcLean.Script.Pq.Checker
import BtcLean.Script.Pq.LeafStep
import BtcLean.Script.Pq.Spend
import BtcLean.Script.Pq.Properties
import BtcLean.Script.Pq.Cost

/-!
  # A post-quantum base layer

  **The output type modelled here is a proposal with no BIP text, not
  consensus.** `BtcLean`'s consensus rule (`Script/Spend`, `Consensus/`) is
  unchanged by this directory. The base layer is a separate rule set, in
  namespace `BtcLean.Script.Pq`: an output that commits to the root of a
  tree of leaf scripts, with no key path, whose leaves are ECC leaves
  (P-521 signatures) or PQC leaves (P-521 and SHRINCS signatures). Both
  verification functions are parameters. `BtcLean/Script/Pq/README.md`
  states every assumption. One concern per module:

  * `LeafKind`, `SigScheme`, `SigSchemes`, `Rule`: the two leaf kinds, the
    two schemes, verification as a parameter, and the rule's parameters;
  * `MerkleProof`: the proof of a leaf: BIP341's control block without the
    internal key;
  * `Checker`: the signature check by key type and the signature message;
  * `LeafStep`: the leaf interpreter: BIP342's, with every non-empty key
    put to the checker;
  * `Spend`: `verifyOutput`, the rule for a spend, and `verifyScript`, the
    rule as a soft fork of the consensus rule;
  * `Properties`: what the definitions give, including the effect of
    disabling ECC leaves.
  * `Cost`: what signature checks should cost in validation budget, and the
    slowest block each choice allows.
-/
