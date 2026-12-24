import BtcLean.Impl.ISA.Core.Bip143.Copy
import BtcLean.Script.Taproot.ControlBlock
import BtcLean.Script.Taproot.Hash

/-!
  # The nodes of an inclusion proof in memory

  btcd keeps the inclusion proof of a control block as one slice and hashes in
  32 bytes of it per round. The reference has a list of nodes. This module
  relates the two.

  Checked claims:
  * The bytes at the offset of a node are the node.
  * One round of the loop is one step along the path of the reference.
  * The BIP341 parser splits a block into its first byte, its key and its nodes.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot

/-- The first `n` nodes of an inclusion proof. -/
def proofNodes (proof : List UInt8) (n : Nat) : List (List UInt8) :=
  (List.range n).map fun j => (proof.drop (32 * j)).take 32

variable {m : Memory} {src : Word} {proof leaf : List UInt8} {i n : Nat}

/-- One more node is one more branch hash. -/
theorem merkleRoot_succ (leaf proof : List UInt8) (n : Nat) :
    merkleRootOfPath leaf (proofNodes proof (n + 1)) =
      tapBranchHash (merkleRootOfPath leaf (proofNodes proof n))
        ((proof.drop (32 * n)).take 32) := by
  simp only [merkleRootOfPath, proofNodes, List.range_succ, List.map_append, List.foldl_append,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]

/-- A node of the proof has 32 bytes. -/
theorem node_length (size : proof.length = 32 * n) (less : i < n) :
    ((proof.drop (32 * i)).take 32).length = 32 := by
  rw [List.length_take, List.length_drop, size]
  omega

/-- A part of a byte string in memory. -/
theorem argument_part {bytes : List UInt8} {size k l : Nat} (small : size < 2 ^ 64)
    (fits : k + l ≤ size) (whole : ShaReply.argument m src (word size) = bytes) :
    ShaReply.argument m (src + word k) (word l) = (bytes.drop k).take l := by
  have part (k : Nat) (le : k < 2 ^ 64) (a : Word) : (ShaReply.argument m a (word k)).length = k :=
    by
    rw [ShaReply.argument, List.length_ofFn]
    exact Nat.mod_eq_of_lt le
  have cut := Core.Bip143.argument_add m src k (l + (size - k - l)) (by omega)
  have rest := Core.Bip143.argument_add m (src + word k) l (size - k - l) (by omega)
  rw [show k + (l + (size - k - l)) = size by omega, whole] at cut
  rw [cut, List.drop_left' (part _ (by omega) _), rest, List.take_left' (part _ (by omega) _)]

/-- The bytes at the offset of a node. -/
theorem node_bytes (small : 32 * n < 2 ^ 64) (less : i < n)
    (bytes : ShaReply.argument m src (word (32 * n)) = proof) :
    ShaReply.argument m (src + word (32 * i)) 32 = (proof.drop (32 * i)).take 32 :=
  argument_part (l := 32) small (by omega) bytes

/-- A block of a valid length parses to its first byte, its key and its
nodes. -/
theorem parse_block {bytes : List UInt8} (size : bytes.length = 33 + 32 * n) (small : n ≤ 128) :
    ControlBlock.parse bytes = some
      { leafVersion := bytes.headD 0 &&& 0xfe
        outputKeyOddY := bytes.headD 0 &&& 1 == 1
        internalKey := (bytes.drop 1).take 32
        path := proofNodes (bytes.drop 33) n } := by
  have valid : ControlBlock.ValidLength bytes.length :=
    (ControlBlock.validLength_iff _).mpr ⟨n, small, size⟩
  have count : (bytes.length - 33) / 32 = n := by omega
  unfold ControlBlock.parse
  rw [ite_eq_left valid, count]
  match bytes, size with
  | _ :: rest, _ => simp [proofNodes, List.drop_drop]

/-- A block of any other length does not parse. -/
theorem parse_wrong {bytes : List UInt8}
    (bad : bytes.length < 33 ∨ 4129 < bytes.length ∨ (bytes.length - 33) % 32 ≠ 0) :
    ControlBlock.parse bytes = none :=
  ControlBlock.parse_eq_none_of_length fun m le eq => by
    have : m ≤ 128 := le
    omega

end BtcLean.Impl.ISA.Taproot
