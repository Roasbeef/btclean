import BtcLean.Script.Taproot.Hash

/-!
  # The proof of a base-layer leaf

  The last witness element of a base-layer spend proves that the revealed
  script is a leaf of the output's tree. It is BIP341's control block
  without the internal key and without a parity bit:

  ```text
  proof = leaf_version ‖ sibling_hash_1 ‖ … ‖ sibling_hash_k
  ```

  one byte of leaf version, then 32 bytes for each level between the leaf
  and the root, with at most 128 levels (BIP341's bound, kept as an
  assumption). The leaf version is the whole first byte. The root a proof
  gives for a script is BIP341's merkle walk from the script's `TapLeaf`
  hash (`Taproot.tapLeafHash`, `Taproot.merkleRootOfPath`), and the spend
  rule compares it with the 32-byte program directly, since there is no
  key to tweak.

  Checked claims:
  * `parse_eq_some_iff`: a proof parses exactly when it is a leaf-version
    byte followed by `32k` bytes with `k ≤ 128`, and its path is those
    bytes in 32-byte pieces.
  * `parse_path_length`, `parse_path_element_length`: a parsed path has at
    most 128 elements, each of 32 bytes.
  * `root_length`: the root a proof gives is 32 bytes.
-/

namespace BtcLean.Script.Pq

/-- A parsed base-layer leaf proof. -/
structure MerkleProof where
  /-- The leaf version: the first byte of the proof. -/
  leafVersion : UInt8
  /-- The sibling hashes, from the leaf towards the root. -/
  path : List (List UInt8)
  deriving DecidableEq

namespace MerkleProof

/-- The longest path a proof may carry: BIP341's 128 levels. -/
def maxPathLength : Nat := 128

/-- Parse a proof: a leaf-version byte, then a whole number of 32-byte
sibling hashes, at most 128 of them. -/
def parse (bytes : List UInt8) : Option MerkleProof :=
  match bytes with
  | [] => none
  | version :: rest =>
    if rest.length % 32 = 0 ∧ rest.length / 32 ≤ maxPathLength then
      some ⟨version, (List.range (rest.length / 32)).map fun j => (rest.drop (32 * j)).take 32⟩
    else none

/-- The bytes of a proof: the leaf version, then the sibling hashes. -/
def encode (proof : MerkleProof) : List UInt8 := proof.leafVersion :: proof.path.flatten

/-- The merkle root a proof gives for a script: the walk along its path
from the script's `TapLeaf` hash under its leaf version. -/
def root (proof : MerkleProof) (script : List UInt8) : List UInt8 :=
  Taproot.merkleRootOfPath (Taproot.tapLeafHash proof.leafVersion script) proof.path

/-- A proof parses exactly when it is a leaf-version byte followed by a
multiple of 32 bytes, at most 128 times 32, and then its leaf version is
that byte and its path those bytes in 32-byte pieces. -/
theorem parse_eq_some_iff (bytes : List UInt8) (proof : MerkleProof) :
    parse bytes = some proof ↔
      ∃ version rest, bytes = version :: rest ∧ rest.length % 32 = 0 ∧
        rest.length / 32 ≤ maxPathLength ∧
        proof = ⟨version,
          (List.range (rest.length / 32)).map fun j => (rest.drop (32 * j)).take 32⟩ := by
  cases bytes with
  | nil => simp [parse]
  | cons version rest =>
    simp only [parse, List.cons.injEq]
    constructor
    · intro h
      split_ifs at h with hv
      cases h
      exact ⟨version, rest, ⟨rfl, rfl⟩, hv.1, hv.2, rfl⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h₁, h₂, rfl⟩
      simp [h₁, h₂]

/-- A parsed proof's path has at most 128 elements. -/
theorem parse_path_length {bytes : List UInt8} {proof : MerkleProof}
    (h : parse bytes = some proof) : proof.path.length ≤ maxPathLength := by
  obtain ⟨_, rest, rfl, -, hlen, rfl⟩ := (parse_eq_some_iff _ _).mp h
  simpa using hlen

/-- Every element of a parsed proof's path is 32 bytes long. -/
theorem parse_path_element_length {bytes : List UInt8} {proof : MerkleProof}
    (h : parse bytes = some proof) {e : List UInt8} (he : e ∈ proof.path) : e.length = 32 := by
  obtain ⟨_, rest, rfl, hmod, -, rfl⟩ := (parse_eq_some_iff _ _).mp h
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨j, hj, rfl⟩ := he
  simp only [List.length_take, List.length_drop]
  have : 32 * (j + 1) ≤ rest.length := by
    have := Nat.div_add_mod rest.length 32
    have := Nat.mul_le_mul_left 32 (Nat.succ_le_of_lt hj)
    omega
  omega

/-- The root a proof gives for a script is 32 bytes long. -/
theorem root_length (proof : MerkleProof) (script : List UInt8) :
    (proof.root script).length = 32 :=
  Taproot.merkleRootOfPath_length_of_length _ (Taproot.tapLeafHash_length _ _)

end MerkleProof

end BtcLean.Script.Pq
