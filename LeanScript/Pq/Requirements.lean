import LeanScript.Pq.CondFrag
import LeanScript.Pq.Key

/-!
  # The requirement vocabulary of a base-layer leaf

  **The base layer is a proposal with no BIP text**
  (`BtcLean/Script/Pq/README.md`).

  The surface syntax writes a base-layer leaf as a requirement list,
  `sig revocation, sha256Unsized revHash, sig pqRevocation`, in script
  order. Every requirement but the last is a verify fragment (`Frag`) and
  the last is the leaf's final fragment (`Tail`), so a word has up to two
  meanings, one per position. `Verify kind` and `Final kind` are `Frag` and
  `Tail` under a name that records the kind of the leaf being written, and
  the namespaces `Verify` and `Final` hold the words:

  | word               | not last (`Verify`)                  | last (`Final`)               |
  |--------------------|--------------------------------------|------------------------------|
  | `sig k`            | `<k> OP_CHECKSIGVERIFY`              | `<k> OP_CHECKSIG`            |
  | `older n`          | `<n> OP_CHECKSEQUENCEVERIFY OP_DROP` | `<n> OP_CHECKSEQUENCEVERIFY` |
  | `after n`          | `<n> OP_CHECKLOCKTIMEVERIFY OP_DROP` | `<n> OP_CHECKLOCKTIMEVERIFY` |
  | `sha256 h`         | `SIZE32 OP_SHA256 <h> OP_EQUAL OP_VERIFY`  | the same, no `OP_VERIFY` |
  | `hash256 h`        | `SIZE32 OP_HASH256 <h> OP_EQUAL OP_VERIFY` | the same, no `OP_VERIFY` |
  | `sha256Unsized h`  | `OP_SHA256 <h> OP_EQUALVERIFY`       | not available                |
  | `hash256Unsized h` | `OP_HASH256 <h> OP_EQUALVERIFY`      | not available                |

  `SIZE32` stands for `OP_SIZE <32> OP_EQUALVERIFY`, the check that the
  preimage is 32 bytes.

  `older`, `after`, `sha256` and `hash256` are the words of the consensus
  requirement vocabulary (`LeanScript/Surface/Requirements.lean`) with the
  same scripts. `sig k` takes a typed key (`LeanScript/Pq/Key.lean`): the
  key's length picks the scheme, and a key with no scheme in the leaf's
  kind (a SHRINCS key in an ECC leaf) is rejected when the leaf is
  elaborated. A lock time that ends a leaf leaves its operand as the
  script's result, so a leaf that ends in a lock time of zero can never be
  spent (`Tail.lock`).

  Each word is a plain definition over the core fragments, so a leaf written
  with them is by `rfl` the leaf written with `Frag` and `Tail`
  constructors.
-/

namespace LeanScript.Pq

open BtcLean BtcLean.Script.Pq

/-- A verify fragment written for a leaf of a kind: a requirement that is
not the last of its leaf. -/
@[nolint unusedArguments]
def Verify (_kind : LeafKind) : Type := Frag

/-- A final fragment written for a leaf of a kind: the last requirement of
its leaf. -/
@[nolint unusedArguments]
def Final (_kind : LeafKind) : Type := Tail

namespace Verify

variable {kind : LeafKind}

/-- A signature under a typed key, then `OP_CHECKSIGVERIFY`: P-521 for a
66-byte key, SHRINCS for a 48-byte key in a PQC leaf. -/
def sig {n : Nat} (key : Bytes n)
    (h : KeyIn kind n := by decide) :
    Verify kind :=
  Frag.sigVerify key.val (h.length_le key) (h.ne_nil key)

/-- The input's relative lock time is at least `n`, then `OP_DROP`. -/
def older (n : LockValue) : Verify kind := Frag.lock true n.val n.isLt

/-- The transaction's lock time is at least `n`, then `OP_DROP`. -/
def after (n : LockValue) : Verify kind := Frag.lock false n.val n.isLt

/-- A 32-byte SHA-256 preimage of a digest. -/
def sha256 (digest : Hash256) : Verify kind := Frag.hashLock .sha256 digest.val digest.property

/-- A 32-byte double-SHA-256 preimage of a digest. -/
def hash256 (digest : Hash256) : Verify kind :=
  Frag.hashLock .hash256 digest.val digest.property

/-- A SHA-256 preimage of a digest, of any size. -/
def sha256Unsized (digest : Hash256) : Verify kind :=
  Frag.hashVerify .sha256 digest.val (by rw [digest.property]; decide)

/-- A double-SHA-256 preimage of a digest, of any size. -/
def hash256Unsized (digest : Hash256) : Verify kind :=
  Frag.hashVerify .hash256 digest.val (by rw [digest.property]; decide)

end Verify

namespace Final

variable {kind : LeafKind}

/-- A signature under a typed key as the leaf's result (`OP_CHECKSIG`):
P-521 for a 66-byte key, SHRINCS for a 48-byte key in a PQC leaf. -/
def sig {n : Nat} (key : Bytes n)
    (h : KeyIn kind n := by decide) :
    Final kind :=
  Tail.sig key.val (h.length_le key) (h.ne_nil key)

/-- The input's relative lock time is at least `n`, as the end of the
script. The operand is the script's result, so with `n = 0` the leaf can
never be spent. -/
def older (n : LockValue) : Final kind := Tail.lock true n.val n.isLt

/-- The transaction's lock time is at least `n`, as the end of the script.
The operand is the script's result, so with `n = 0` the leaf can never be
spent. -/
def after (n : LockValue) : Final kind := Tail.lock false n.val n.isLt

/-- A 32-byte SHA-256 preimage of a digest, as the leaf's result. -/
def sha256 (digest : Hash256) : Final kind := Tail.hashLock .sha256 digest.val digest.property

/-- A 32-byte double-SHA-256 preimage of a digest, as the leaf's result. -/
def hash256 (digest : Hash256) : Final kind :=
  Tail.hashLock .hash256 digest.val digest.property

end Final

end LeanScript.Pq
