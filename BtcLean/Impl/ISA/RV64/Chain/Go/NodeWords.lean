import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.Symbolic.ByteStrings
import BtcLean.Impl.ISA.Symbolic.Solve

/-!
  # The fields of a new block node

  btcd builds a blockNode on the stack, copies it to its place and then fills
  in the fields that depend on the parent. This describes the object while it
  can still change.

  Checked claims:
  * `NodeWords.same`: the fields stay while the memory of the object does.
  * `NodeWords.copy`: a copy has the same fields.
  * `NodeWords.link`: new values for the links and the height keep the fields of
    the header.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The object at `a` has the pointer `p` to its parent, the pointer `s` to an
older ancestor, the pointer `w` to its total work, the height `n` and the fields
of the header `h`. Its status is zero. -/
structure NodeWords (m : Memory) (a p s w : Word) (n : Nat) (h : BlockHeader) : Prop where
  /-- The parent. -/
  parent : readLE m a 8 = p
  /-- The older ancestor. -/
  skip : readLE m (a + 8#64) 8 = s
  /-- The hash of the block. -/
  hash : Symbolic.Bytes m (a + 16#64) h.hash.bytes
  /-- The total work. -/
  sum : readLE m (a + 48#64) 8 = w
  /-- The height. -/
  height : readLE m (a + 56#64) 4 = BitVec.ofNat 64 n
  /-- The version. -/
  version : readLE m (a + 60#64) 4 = BitVec.ofNat 64 h.version.toNat
  /-- The compact target. -/
  bits : readLE m (a + 64#64) 4 = BitVec.ofNat 64 h.bits.toNat
  /-- The nonce. -/
  nonce : readLE m (a + 68#64) 4 = BitVec.ofNat 64 h.nonce.toNat
  /-- The time in seconds since 1970. -/
  time : readLE m (a + 72#64) 8 = BitVec.ofNat 64 h.time.toNat
  /-- The merkle root. -/
  root : Symbolic.Bytes m (a + 80#64) h.merkleRoot.bytes
  /-- The status. -/
  status : readLE m (a + 112#64) 1 = 0#64

variable {m heap : Memory} {a b p s w : Word} {n : Nat} {h : BlockHeader}

private theorem part (copy : Copy m heap a b 120) (k : Nat) {i : Nat} (le : k + i ≤ 120) :
    Copy m heap (a + BitVec.ofNat 64 k) (b + BitVec.ofNat 64 k) i := fun j lt => by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact copy _ (by omega)

/-- A copy has the same fields. -/
theorem NodeWords.copy (node : NodeWords m b p s w n h) (copy : Copy m heap a b 120) :
    NodeWords heap a p s w n h where
  parent := (read_copied fun i lt => copy i (by omega)).trans node.parent
  skip := (read_copied (part copy 8 (by decide))).trans node.skip
  hash := node.hash.copy h.hash.2.le (part copy 16 (by decide))
  sum := (read_copied (part copy 48 (by decide))).trans node.sum
  height := (read_copied (part copy 56 (by decide))).trans node.height
  version := (read_copied (part copy 60 (by decide))).trans node.version
  bits := (read_copied (part copy 64 (by decide))).trans node.bits
  nonce := (read_copied (part copy 68 (by decide))).trans node.nonce
  time := (read_copied (part copy 72 (by decide))).trans node.time
  root := node.root.copy h.merkleRoot.2.le (part copy 80 (by decide))
  status := (read_copied (part copy 112 (by decide))).trans node.status

/-- Unchanged memory keeps the fields. -/
theorem NodeWords.same (node : NodeWords m a p s w n h) (same : Same (a, 120) m heap) :
    NodeWords heap a p s w n h :=
  node.copy fun _ lt => same _ (hits_offset lt)

/-- New links give a node at another place of the chain. -/
theorem NodeWords.link {p' s' w' : Word} {n' : Nat} (node : NodeWords m a p s w n h)
    (parent : readLE heap a 8 = p') (skip : readLE heap (a + 8#64) 8 = s')
    (sum : readLE heap (a + 48#64) 8 = w')
    (height : readLE heap (a + 56#64) 4 = BitVec.ofNat 64 n') (one : Same (a + 16#64, 32) m heap)
    (two : Same (a + 60#64, 60) m heap) : NodeWords heap a p' s' w' n' h where
  parent := parent
  skip := skip
  hash := node.hash.same h.hash.2 one
  sum := sum
  height := height
  version := (two.read (by region)).trans node.version
  bits := (two.read (by region)).trans node.bits
  nonce := (two.read (by region)).trans node.nonce
  time := (two.read (by region)).trans node.time
  root := node.root.same (n := 32) h.merkleRoot.2 fun x hit =>
    two x ((by region : Part (a + 80#64, 32) (a + 60#64, 60)) x hit)
  status := (two.read (by region)).trans node.status

end BtcLean.Impl.ISA.RV64.Go
