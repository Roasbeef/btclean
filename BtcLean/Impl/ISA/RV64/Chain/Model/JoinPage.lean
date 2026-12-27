import BtcLean.Impl.ISA.RV64.Chain.Model.HashIn
import BtcLean.Impl.ISA.RV64.Chain.Model.IndexMaps
import BtcLean.Impl.ISA.RV64.Chain.Model.NetworkBytes
import BtcLean.Impl.ISA.RV64.Chain.Model.Nodes
import BtcLean.Impl.ISA.RV64.Chain.Model.ReorgPage

/-!
  # A page with the genesis block and one new block

  The best chain only has the genesis block, and the database only has this block. The page has
  the BlockChain, the node of the genesis block, the block index with its map and its set, the
  view of the best chain, and the btcutil.Block of the new block. The hash of the new block
  comes last, for the library.

  Checked claims:
  * `Holds.joinChain`, `Holds.joinClock`, `Holds.joinNode`, `Holds.joinIndex`,
    `Holds.joinBox`: the bytes of the page have these objects.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go Wide

/-- The BlockChain with the parameters `p` of a network at `e`. The words of its lock are `s`
and `c`. A writer that holds the lock has the words 1 and 0xc0000000. Its time source is the
object at `0x100000000`. -/
def joinChain (e : Nat) (p : PowParams) (s c : Nat) : List (BitVec 8) :=
  le 32 0 ++ (le 8 databaseTable.toNat ++ (le 8 0 ++ (le 8 e ++
    ((le 8 0x5d9970 ++ (le 8 0x100000000 ++ le 32 0)) ++
    (le 8 (p.targetTimespan / 4) ++ (le 8 (p.targetTimespan * 4) ++ (le 4 p.interval ++
      (le 4 s ++ (le 12 0 ++ (le 4 c ++ (le 4 0 ++ (le 12 0 ++ (le 8 0x0f800200 ++
        (le 8 0x0f800240 ++ (le 64 0 ++ (le 8 0 ++ le 8 0))))))))))))))))

/-- The node of the genesis block `g`. The status says that the database has the block and that
it is valid. -/
def joinNode (g : BlockHeader) : List (BitVec 8) :=
  nodeHead 0x0f800100 0 0 0 g ++ (le 1 3 ++ (le 7 0 ++ nodeWork 0x0f800100 (chainWork [g])))

/-- The block index, the view of the best chain, its array, the set of the changed nodes and the
map with the hash of the genesis block. -/
def joinIndex (g : BlockHeader) : List (BitVec 8) :=
  le 8 databaseTable.toNat ++ (le 16 0 ++ (le 4 0 ++ (le 12 0 ++ (le 4 0 ++ (le 4 0 ++
    (le 8 0x0f800270 ++ (le 8 0x0f800268 ++ (le 4 0 ++ (le 4 0 ++ (le 8 0x0f800260 ++
      (le 8 1 ++ (le 8 1 ++ (le 8 0x0f800100 ++ (le 8 0 ++ (le 8 0x0f800280 ++ (le 8 0 ++
        (g.hash.bytes.map UInt8.toBitVec ++ (le 8 0 ++ le 8 0x0f800100))))))))))))))))))

/-- The btcutil.Block with the message at `msg` and the `n` transactions at `txs`, and the
hash `new` of the block. -/
def joinBox (msg txs n : Nat) (new : Hash256) : List (BitVec 8) :=
  le 8 msg ++ (le 8 0 ++ (le 8 0 ++ (le 8 0 ++ (le 8 0 ++ (le 8 0 ++ (le 8 0 ++ (le 8 0 ++
    (le 8 0 ++ (sliceBytes txs n ++ (le 1 1 ++ (le 7 0 ++ new.bytes.map UInt8.toBitVec)))))))))))

/-- The page at the address 0x0f800000. -/
def joinPage (e : Nat) (p : PowParams) (g : BlockHeader) (msg txs n : Nat) (new : Hash256)
    (s c : Nat) : List (BitVec 8) :=
  joinChain e p s c ++ (joinNode g ++ (joinIndex g ++ joinBox msg txs n new))

variable {e msg txs n s c : Nat} {p : PowParams} {g : BlockHeader} {new : Hash256}

private theorem hash_size (h : Hash256) : (h.bytes.map UInt8.toBitVec).length = 32 := by
  rw [List.length_map]
  exact h.2

/-- The size of the first part. -/
theorem joinChain_length : (joinChain e p s c).length = 256 := by simp [joinChain]

/-- The size of the node. -/
theorem joinNode_length : (joinNode g).length = 256 := by
  simp only [joinNode, List.length_append, nodeHead_length, le_length,
    nodeWork_length (l := [g]) (show 1 ≤ 4096 by decide)]

/-- The size of the index. -/
theorem joinIndex_length : (joinIndex g).length = 176 := by
  simp only [joinIndex, List.length_append, le_length, hash_size]

/-- The size of the block. -/
theorem joinBox_length : (joinBox msg txs n new).length = 136 := by
  simp only [joinBox, List.length_append, le_length, hash_size, sliceBytes_length]

/-- The size of the page. -/
theorem joinPage_length : (joinPage e p g msg txs n new s c).length = 824 := by
  simp only [joinPage, List.length_append, joinChain_length, joinNode_length, joinIndex_length,
    joinBox_length]

/-- The parts that no function changes. -/
def joinInputs : List (Word × Nat) :=
  [(0x0f800000#64, 124), (0x0f800094#64, 92), (0x0f800100#64, 112), (0x0f800178#64, 136),
    (0x0f800200#64, 24), (0x0f800230#64, 8), (0x0f8002b0#64, 8), (0x0f8002f8#64, 25),
    (0x0f800318#64, 32)]

variable {S : Given} {m : Memory} {serve : Word → Btcd.RiscV.State → Btcd.RiscV.State}

/-- The fields of the BlockChain. -/
theorem Holds.joinChain
    (at_ : Holds ⟨fun _ => True, m⟩ 0x0f800000 (joinPage e p g msg txs n new s c))
    (low : e < 2 ^ 63) (small : p.targetTimespan * 4 < 2 ^ 32) (one : s < 2 ^ 32)
    (two : c < 2 ^ 32) :
    readLE m 0x0f800008#64 8 = 0#64 ∧ readLE m 0x0f800020#64 8 = databaseTable ∧
      readLE m 0x0f800030#64 8 = BitVec.ofNat 64 e ∧
      (readLE m 0x0f800068#64 8 = BitVec.ofNat 64 (p.targetTimespan / 4) ∧
        readLE m 0x0f800070#64 8 = BitVec.ofNat 64 (p.targetTimespan * 4) ∧
        readLE m 0x0f800078#64 4 = BitVec.ofNat 64 p.interval) ∧
      (readLE m 0x0f80007c#64 4 = BitVec.ofNat 64 s ∧
        readLE m 0x0f80008c#64 4 = BitVec.ofNat 64 c ∧ readLE m 0x0f800090#64 4 = 0#64) ∧
      (readLE m 0x0f8000a0#64 8 = 0x0f800200#64 ∧ readLE m 0x0f8000a8#64 8 = 0x0f800240#64) ∧
      readLE m 0x0f8000f0#64 8 = 0#64 ∧ readLE m 0x0f8000f8#64 8 = 0#64 := by
  have few : p.interval ≤ p.targetTimespan := Nat.div_le_self ..
  have h0 : Holds ⟨fun _ => True, m⟩ 0x0f800000 (le 8 0 ++ (le 8 0 ++ le 16 0)) := at_.left.left
  have h1 := at_.left.right
  have h2 := h1.right.right
  have h3 := h2.right.right
  have h4 := h3.right
  have h5 := h4.right
  have h6 := h5.right
  have h7 := h6.right.right
  have h8 := h7.right
  have h9 := h8.right.right
  have h10 := h9.right
  have h11 := h10.right.right
  have h12 := h11.right
  have h00 := h0.right
  simp only [le_length, Nat.reduceAdd] at h00 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact ⟨h00.left.number (by decide) (by decide), h1.left.number (by decide) (by decide),
    h2.left.number (by decide) (by omega),
    ⟨h3.left.number (by decide) (by omega), h4.left.number (by decide) (by omega),
      h5.left.number (by decide) (by omega)⟩,
    ⟨h6.left.number (by decide) (by omega), h7.left.number (by decide) (by omega),
      h8.left.number (by decide) (by decide)⟩,
    ⟨h9.left.number (by decide) (by decide), h10.left.number (by decide) (by decide)⟩,
    h11.left.number (by decide) (by decide), h12.number (by decide) (by decide)⟩

/-- The time source of the BlockChain. -/
theorem Holds.joinClock
    (at_ : Holds ⟨fun _ => True, m⟩ 0x0f800000 (joinPage e p g msg txs n new s c)) :
    readLE m 0x0f800038#64 8 = 0x5d9970#64 ∧ readLE m 0x0f800040#64 8 = 0x100000000#64 := by
  have h0 := at_.left.right.right.right.right.left
  simp only [le_length, Nat.reduceAdd] at h0
  have h1 := h0.right
  simp only [le_length, Nat.reduceAdd] at h1
  exact ⟨h0.left.number (by decide) (by decide), h1.left.number (by decide) (by decide)⟩

/-- The node of the genesis block. -/
theorem Holds.joinNode (S : Given)
    (at_ : Holds ⟨fun _ => True, m⟩ 0x0f800000 (joinPage e p g msg txs n new s c)) :
    ChainAt (program serve) (S.keep m joinInputs) 0x0f800100#64 [g] ∧
      readLE m 0x0f800170#64 1 = 3#64 := by
  have node := at_.right.left
  have size : (nodeWork 0x0f800100 (chainWork [g])).length = 136 :=
    nodeWork_length (l := [g]) (by simp)
  simp only [joinChain_length, Nat.reduceAdd] at node
  have status := node.right
  have work := status.right.right
  simp only [nodeHead_length, le_length, Nat.reduceAdd] at status work
  exact ⟨Holds.node (l := []) (node.left.keep (by rw [nodeHead_length]; simp [joinInputs]))
    (work.keep (by rw [size]; simp [joinInputs])) (by decide) (by decide) (by simp) (by decide)
    rfl (.inl rfl), status.left.number (by decide) (by decide)⟩

/-- The block index and the view. -/
theorem Holds.joinIndex
    (at_ : Holds ⟨fun _ => True, m⟩ 0x0f800000 (joinPage e p g msg txs n new s c)) :
    readLE m 0x0f800200#64 8 = databaseTable ∧
      (readLE m 0x0f800218#64 4 = 0#64 ∧ readLE m 0x0f800228#64 4 = 0#64 ∧
        readLE m 0x0f80022c#64 4 = 0#64) ∧
      (readLE m 0x0f800230#64 8 = 0x0f800270#64 ∧ readLE m 0x0f800238#64 8 = 0x0f800268#64) ∧
      readLE m 0x0f800240#64 4 = 0#64 ∧
      (readLE m 0x0f800248#64 8 = 0x0f800260#64 ∧ readLE m 0x0f800250#64 8 = 1#64 ∧
        readLE m 0x0f800258#64 8 = 1#64) ∧
      readLE m 0x0f800260#64 8 = 0x0f800100#64 ∧ readLE m 0x0f800268#64 8 = 0#64 ∧
      (readLE m 0x0f800270#64 8 = 0x0f800280#64 ∧ readLE m 0x0f800278#64 8 = 0#64) ∧
      keyAt m 0x0f800280#64 32 = g.hash.bytes.map UInt8.toBitVec ∧
      readLE m 0x0f8002a0#64 8 = 0#64 ∧ readLE m 0x0f8002a8#64 8 = 0x0f800100#64 := by
  have h0 := at_.right.right.left
  have h1 := h0.right.right
  have h2 := h1.right.right
  have h3 := h2.right
  have h4 := h3.right
  have h5 := h4.right
  have h6 := h5.right
  have h7 := h6.right.right
  have h8 := h7.right
  have h9 := h8.right
  have h10 := h9.right
  have h11 := h10.right
  have h12 := h11.right
  have h13 := h12.right
  have h14 := h13.right
  have h15 := h14.right
  have h16 := h15.right
  simp only [joinChain_length, joinNode_length, le_length, hash_size, Nat.reduceAdd]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  refine ⟨h0.left.number (by decide) (by decide),
    ⟨h1.left.number (by decide) (by decide), h2.left.number (by decide) (by decide),
      h3.left.number (by decide) (by decide)⟩,
    ⟨h4.left.number (by decide) (by decide), h5.left.number (by decide) (by decide)⟩,
    h6.left.number (by decide) (by decide),
    ⟨h7.left.number (by decide) (by decide), h8.left.number (by decide) (by decide),
      h9.left.number (by decide) (by decide)⟩,
    h10.left.number (by decide) (by decide), h11.left.number (by decide) (by decide),
    ⟨h12.left.number (by decide) (by decide), h13.left.number (by decide) (by decide)⟩, ?_,
    h15.left.number (by decide) (by decide), h16.number (by decide) (by decide)⟩
  refine List.ext_getElem (by simp [keyAt, g.hash.length_val]) fun j one two => ?_
  have := (h14.left.2 j two).2
  rw [BitVec.ofNat_add] at this
  simpa only [keyAt, List.getElem_map, List.getElem_range] using this

/-- The new block and its hash. All fields that btcd computes later are zero. -/
theorem Holds.joinBox (S : Given)
    (at_ : Holds ⟨fun _ => True, m⟩ 0x0f800000 (joinPage e p g msg txs n new s c))
    (low : msg < 2 ^ 64 ∧ txs < 2 ^ 64 ∧ n < 2 ^ 63) :
    readLE m 0x0f8002b0#64 8 = BitVec.ofNat 64 msg ∧
      (readLE m 0x0f8002c0#64 8 = 0#64 ∧ readLE m 0x0f8002d8#64 8 = 0#64 ∧
        readLE m 0x0f8002e8#64 8 = 0#64 ∧ readLE m 0x0f8002f0#64 4 = 0#64) ∧
      readLE m 0x0f8002f8#64 8 = BitVec.ofNat 64 txs ∧
      Slice ⟨fun _ => True, m⟩ 0x0f8002f8#64 n ∧ readLE m 0x0f800310#64 1 = 1#64 ∧
      HashIn (S.keep m joinInputs) 0x0f800318#64 new := by
  have h0 := at_.right.right.right
  have h1 := h0.right.right
  have h2 := h1.right.right.right
  have h3 := h2.right.right
  have h4 := h3.right
  have h5 := h4.right
  have h6 := h5.right
  have h7 := h6.right.right
  simp only [joinChain_length, joinNode_length, joinIndex_length, le_length, sliceBytes_length,
    Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7
  have h4' : Holds ⟨fun _ => True, m⟩ 0x0f8002f0 (le 4 0 ++ le 4 0) := h4.left
  have s1 := h5.left.right
  have s2 := s1.right
  simp only [le_length, Nat.reduceAdd] at s1 s2
  exact ⟨h0.left.number (by decide) (by omega),
    ⟨h1.left.number (by decide) (by decide), h2.left.number (by decide) (by decide),
      h3.left.number (by decide) (by decide), h4'.left.number (by decide) (by decide)⟩,
    h5.left.left.number (by decide) (by omega),
    ⟨s1.left.number (by decide) (by omega), low.2.2, n, s2.number (by decide) (by omega), le_rfl,
      low.2.2⟩, h6.left.number (by decide) (by decide),
    HashIn.of (serve := fun _ => id)
      (h7.keep (by rw [hash_size]; simp [joinInputs])).map⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
