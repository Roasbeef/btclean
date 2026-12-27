import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Model.BigBytes

/-!
  # Any chain of block nodes in memory

  btcd has one node for each block of a chain. Here the nodes lie one behind the
  other, each in 256 bytes, with the work of the chain behind its node.

  Checked claims:
  * `Holds.node`: the bytes of one node make a chain longer by one block. The
    status of the block is not among these bytes.
  * `Holds.chain`: the nodes of a chain satisfy `ChainAt`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go Wide

/-- The address of the last node of a chain whose first node is at `a`. -/
def tip (a : Nat) (l : List BlockHeader) : Nat := if l = [] then 0 else a + 256 * (l.length - 1)

/-- The first 112 bytes of the node at `b` for the header `h` at the height `n`.
The parent is at `parent`, and the ancestor for long steps at `skip`. -/
def nodeHead (b parent skip n : Nat) (h : BlockHeader) : List (BitVec 8) :=
  le 8 parent ++ (le 8 skip ++ (h.hash.bytes.map UInt8.toBitVec ++ (le 8 (b + 120) ++ (le 4 n ++
    (le 4 h.version.toNat ++ (le 4 h.bits.toNat ++ (le 4 h.nonce.toNat ++ (le 8 h.time.toNat ++
      h.merkleRoot.bytes.map UInt8.toBitVec))))))))

/-- The work of the chain up to the node at `b`. It lies behind the node. -/
def nodeWork (b work : Nat) : List (BitVec 8) :=
  bigBytes (b + 120) work ++ le (104 - 8 * digits work) 0

/-- The node for the header `h` behind the chain `rest`. -/
def nodeBytes (a : Nat) (h : BlockHeader) (rest : List BlockHeader) : List (BitVec 8) :=
  let b := a + 256 * rest.length
  nodeHead b (tip a rest) (if rest = [] then 0 else a + 256 * skipHeight rest.length) rest.length
    h ++ (le 8 0 ++ nodeWork b (chainWork (h :: rest)))

/-- The nodes of a chain. -/
def chainBytes (a : Nat) : List BlockHeader → List (BitVec 8)
  | [] => []
  | h :: rest => chainBytes a rest ++ nodeBytes a h rest

variable {S : Given} {a : Nat} {h : BlockHeader} {l : List BlockHeader}
  {serve : Word → Btcd.RiscV.State → Btcd.RiscV.State}

private theorem work_le (l : List BlockHeader) : chainWork l ≤ l.length * 2 ^ 256 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons h l ih =>
    have one : blockProof h.bits ≤ 2 ^ 256 := by
      unfold blockProof
      split
      · exact Nat.zero_le _
      · have := Nat.div_le_self (2 ^ 256 - 1 - setCompact h.bits) (setCompact h.bits + 1)
        omega
    rw [chainWork, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.add_comm]
    exact Nat.add_le_add ih one

private theorem work_digits (few : l.length ≤ 4096) : digits (chainWork l) ≤ 5 := by
  have : chainWork l < 2 ^ 270 := (work_le l).trans_lt (by omega)
  have := Nat.size_le.mpr this
  unfold digits
  omega

private theorem hash_length (h : BlockHeader) : (h.hash.bytes.map UInt8.toBitVec).length = 32 := by
  rw [List.length_map]
  exact h.hash.2

private theorem root_length (h : BlockHeader) :
    (h.merkleRoot.bytes.map UInt8.toBitVec).length = 32 := by
  rw [List.length_map]
  exact h.merkleRoot.2

/-- The size of the first part. -/
theorem nodeHead_length {b parent skip n : Nat} : (nodeHead b parent skip n h).length = 112 := by
  simp only [nodeHead, List.length_append, hash_length, root_length, le_length]

/-- The size of the last part. -/
theorem nodeWork_length {b : Nat} (few : l.length ≤ 4096) :
    (nodeWork b (chainWork l)).length = 136 := by
  have := work_digits few
  simp only [nodeWork, List.length_append, le_length, bigBytes, sliceBytes_length]
  omega

/-- A node has 256 bytes. -/
theorem nodeBytes_length (few : l.length < 4096) : (nodeBytes a h l).length = 256 := by
  simp only [nodeBytes, List.length_append, nodeHead_length, le_length,
    nodeWork_length (l := h :: l) few, Nat.reduceAdd]

/-- The size of the nodes. -/
theorem chainBytes_length (few : l.length ≤ 4096) : (chainBytes a l).length = 256 * l.length := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    rw [List.length_cons] at few ⊢
    rw [chainBytes, List.length_append, ih (by omega), nodeBytes_length few]
    omega

/-- The two parts of a node make the chain longer. -/
theorem Holds.node {b parent skip : Nat} (head : Holds S b (nodeHead b parent skip l.length h))
    (work : Holds S (b + 120) (nodeWork b (chainWork (h :: l)))) (even : b % 8 = 0) (some : 0 < b)
    (few : l.length < 4096) (low : parent < 2 ^ 63 ∧ skip < 2 ^ 63)
    (chain : ChainAt (program serve) S (BitVec.ofNat 64 parent) l)
    (link : BitVec.ofNat 64 skip = 0#64 ∨ BitVec.ofNat 64 skip =
      back S (BitVec.ofNat 64 b) (l.length - skipHeight l.length)) :
    ChainAt (program serve) S (BitVec.ofNat 64 b) (h :: l) := by
  have room := work.1
  have few' := work_digits (l := h :: l) few
  have big := work.left.words (serve := serve) (by omega) (by omega)
  have h1 := head.right
  have h2 := h1.right
  have h3 := h2.right
  have h4 := h3.right
  have h5 := h4.right
  have h6 := h5.right
  have h7 := h6.right
  have h8 := h7.right
  have h9 := h8.right
  simp only [hash_length, le_length, Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have place := h3.left.number (by decide) (by omega)
  have up := head.left.number (by decide) (by omega)
  have far := h1.left.number (by decide) (by omega)
  rw [BitVec.ofNat_add b 48] at place
  refine ⟨⟨fun zero => ?_, ?_, head.within nodeHead_length.ge, ?_, ?_, by omega, ?_, ?_, ?_, ?_,
    ?_⟩, ?_, ?_, _, _, _, place ▸ big⟩
  · have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  · have eq : (BitVec.ofNat 64 b).toNat = b := by rw [BitVec.toNat_ofNat]; omega
    exact ⟨by dsimp only; rwa [eq], by dsimp only; omega, fun _ _ => trivial⟩
  all_goals try rw [← BitVec.ofNat_add]
  · exact h2.left.map
  · exact h4.left.number (by decide) (by omega)
  · exact h5.left.number (by decide) h.version.toNat_lt
  · exact h6.left.number (by decide) h.bits.toNat_lt
  · exact h7.left.number (by decide) h.nonce.toNat_lt
  · exact h8.left.number (by decide) (h.time.toNat_lt.trans (by decide))
  · exact h9.map
  · rwa [up]
  · rwa [far]

private theorem Holds.last (few : l.length < 4096) (at_ : Holds S a (chainBytes a (h :: l))) :
    Holds S (a + 256 * l.length) (nodeBytes a h l) := by
  have := at_.right
  rwa [chainBytes_length few.le] at this

private theorem Holds.parent (few : l.length < 4096) (at_ : Holds S a (chainBytes a (h :: l))) :
    readLE S.start (BitVec.ofNat 64 (a + 256 * l.length)) 8 = BitVec.ofNat 64 (tip a l) := by
  have last := at_.last few
  refine last.left.left.number (by decide) ?_
  have := last.1
  unfold tip
  split <;> omega

private theorem Holds.back {k : Nat} (few : l.length < 4096)
    (at_ : Holds S a (chainBytes a (h :: l))) (le : k ≤ l.length) :
    back S (BitVec.ofNat 64 (a + 256 * l.length)) k =
      BitVec.ofNat 64 (a + 256 * (l.length - k)) := by
  induction k generalizing h l with
  | zero => rfl
  | succ k ih =>
    rw [Go.back, at_.parent few]
    cases l with
    | nil => cases le
    | cons h' l =>
      rw [List.length_cons] at few le ⊢
      rw [tip, ite_eq_right (by cases ·), List.length_cons, Nat.add_sub_cancel,
        ih (by omega) at_.left (by omega)]
      congr 3
      omega

/-- The bytes give a chain. -/
theorem Holds.chain (at_ : Holds S a (chainBytes a l)) (even : a % 8 = 0) (some : 0 < a)
    (few : l.length ≤ 4096) : ChainAt (program serve) S (BitVec.ofNat 64 (tip a l)) l := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    have less : l.length < 4096 := few
    have node := at_.last less
    have room := node.1
    rw [nodeBytes_length less] at room
    have work := node.right.right
    rw [nodeHead_length, le_length, Nat.add_assoc] at work
    rw [tip, ite_eq_right (by cases ·), List.length_cons, Nat.add_sub_cancel]
    refine node.left.node work (by omega) (by omega) less ⟨?_, ?_⟩ (ih at_.left (by omega)) ?_
    · unfold tip
      split <;> omega
    · split
      · decide
      · have := skipHeight_lt (n := l.length) (List.length_pos_iff.mpr ‹_›)
        omega
    · by_cases first : l = []
      · exact .inl (by rw [ite_eq_left first])
      · have := skipHeight_lt (n := l.length) (List.length_pos_iff.mpr first)
        rw [ite_eq_right first, at_.back less (Nat.sub_le _ _), Nat.sub_sub_self this.le]
        exact .inr rfl

end BtcLean.Impl.ISA.RV64.Chain.Model
