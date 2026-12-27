import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Model.BigBytes

/-!
  # Any chain of block nodes in memory

  btcd has one node for each block of a chain. Here the nodes lie one behind the
  other, each in 256 bytes, with the work of the chain behind its node.

  Checked claims:
  * `Holds.chain`: these bytes satisfy `ChainAt`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go Wide

/-- The address of the last node of a chain whose first node is at `a`. -/
def tip (a : Nat) (l : List BlockHeader) : Nat := if l = [] then 0 else a + 256 * (l.length - 1)

/-- The node for the header `h` behind the chain `rest`. -/
def nodeBytes (a : Nat) (h : BlockHeader) (rest : List BlockHeader) : List (BitVec 8) :=
  let at_ := a + 256 * rest.length
  let work := chainWork (h :: rest)
  le 8 (tip a rest) ++ (le 8 (if rest = [] then 0 else a + 256 * skipHeight rest.length) ++
    (h.hash.bytes.map UInt8.toBitVec ++ (le 8 (at_ + 120) ++ (le 4 rest.length ++
      (le 4 h.version.toNat ++ (le 4 h.bits.toNat ++ (le 4 h.nonce.toNat ++
        (le 8 h.time.toNat ++ (h.merkleRoot.bytes.map UInt8.toBitVec ++ (le 8 0 ++
          (bigBytes (at_ + 120) work ++ le (104 - 8 * digits work) 0)))))))))))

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

/-- A node has 256 bytes. -/
theorem nodeBytes_length (few : l.length < 4096) : (nodeBytes a h l).length = 256 := by
  have := work_digits (l := h :: l) few
  simp only [nodeBytes, List.length_append, hash_length, root_length, le_length, bigBytes,
    sliceBytes_length]
  omega

/-- The size of the nodes. -/
theorem chainBytes_length (few : l.length ≤ 4096) : (chainBytes a l).length = 256 * l.length := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    rw [List.length_cons] at few ⊢
    rw [chainBytes, List.length_append, ih (by omega), nodeBytes_length few]
    omega

private theorem Holds.last (few : l.length < 4096) (at_ : Holds S a (chainBytes a (h :: l))) :
    Holds S (a + 256 * l.length) (nodeBytes a h l) := by
  have := at_.right
  rwa [chainBytes_length few.le] at this

private theorem Holds.parent (few : l.length < 4096) (at_ : Holds S a (chainBytes a (h :: l))) :
    readLE S.start (BitVec.ofNat 64 (a + 256 * l.length)) 8 = BitVec.ofNat 64 (tip a l) := by
  have last := at_.last few
  refine last.left.number (by decide) ?_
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
    have size := nodeBytes_length (a := a) (h := h) less
    have few' := work_digits few
    have parent := at_.parent less
    rw [tip, ite_eq_right (by cases ·), List.length_cons, Nat.add_sub_cancel]
    have h1 := node.right
    have h2 := h1.right
    have h3 := h2.right
    have h4 := h3.right
    have h5 := h4.right
    have h6 := h5.right
    have h7 := h6.right
    have h8 := h7.right
    have h9 := h8.right
    have h10 := h9.right.right.left
    simp only [hash_length, root_length, le_length, Nat.add_assoc, Nat.reduceAdd]
      at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    simp only [← Nat.add_assoc] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    have work := h10.words (serve := serve) (by omega) (by omega)
    have link := h3.left.number (by decide) (by omega)
    rw [BitVec.ofNat_add (a + 256 * l.length) 48] at link
    refine ⟨⟨fun zero => ?_, node.shown (by omega) (by omega), node.within (by omega), ?_, ?_,
      by omega, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, _, _, _, link ▸ work⟩
    · have := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    all_goals try rw [← BitVec.ofNat_add]
    · exact h2.left.map
    · exact h4.left.number (by decide) (by omega)
    · exact h5.left.number (by decide) h.version.toNat_lt
    · exact h6.left.number (by decide) h.bits.toNat_lt
    · exact h7.left.number (by decide) h.nonce.toNat_lt
    · exact h8.left.number (by decide) (h.time.toNat_lt.trans (by decide))
    · exact h9.left.map
    · rw [parent]
      exact ih at_.left (by omega)
    · have skip := h1.left.number (by decide) (by
        split
        · decide
        · have := skipHeight_lt (n := l.length) (List.length_pos_iff.mpr ‹_›)
          omega)
      rw [skip]
      by_cases first : l = []
      · exact .inl (by rw [ite_eq_left first])
      · have := skipHeight_lt (n := l.length) (List.length_pos_iff.mpr first)
        rw [ite_eq_right first, at_.back less (Nat.sub_le _ _), Nat.sub_sub_self this.le]
        exact .inr rfl

end BtcLean.Impl.ISA.RV64.Chain.Model
