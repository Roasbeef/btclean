import BtcLean.Script.Pq.Cost.Rules
import Mathlib.Tactic.Linarith

/-!
  # What it costs to open a merkle-root output

  Before a leaf of a base-layer output runs, a verifier hashes the revealed
  script into a `TapLeaf` hash and walks the proof to the root
  (`MerkleProof.root`). Each signature check then hashes one signature
  message. None of this is charged to the validation budget, in the model
  or in BIP342. This module counts it, so that leaving it out is a checked
  decision.

  The first block of a BIP340 tagged hash is the tag, whose state a verifier
  computes once, so it is not counted.

  Taproot's script path does the same hashing, one more hash for the tweak,
  and an elliptic-curve operation that checks the output key against the
  internal key. A merkle-root output has no internal key and does none of
  that (`Platform.tweak` is its measured time).

  Checked claims:
  * `openCompressions_self_funding`: at BIP342's rate the work of opening an
    output is worth less than a thirtieth of the witness bytes that carry
    the script and the proof, plus three units, at every script size and
    depth. Those bytes are part of the budget, so a deeper tree gives a
    spender more budget than it uses.
  * `sighashCompressions_eq`: a signature message takes four compressions.
-/

namespace BtcLean.Script.Pq.Cost

/-- The compressions of the walk from a revealed script to the root: the
leaf version, a length of at most five bytes and the script, then two
32-byte hashes for each level. -/
def openCompressions (script depth : Nat) : Nat :=
  sha256Blocks (6 + script) + depth * sha256Blocks 64

/-- The compressions of one script-path signature message with the default
hash type: the epoch, hash type, version and lock time, five transaction
hashes, the spend type and input index, and BIP342's leaf hash, key version
and code separator position. -/
def sighashCompressions : Nat := sha256Blocks (1 + 1 + 4 + 4 + 5 * 32 + 1 + 4 + (32 + 1 + 4))

theorem sighashCompressions_eq : sighashCompressions = 4 := by decide

/-- Opening an output is paid for many times over by its own bytes. The right
side is thirty times three units and the bytes of the script and the proof,
in the scale of `workCharge`. -/
theorem openCompressions_self_funding (script depth : Nat) :
    30 * (50 * openCompressions script depth) ≤
      schnorrCompressions * (90 + (script + (1 + 32 * depth))) := by
  simp only [openCompressions, sha256Blocks, schnorrCompressions]
  omega

end BtcLean.Script.Pq.Cost
