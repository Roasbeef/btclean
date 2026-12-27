import BtcLean.Impl.ISA.RV64.Chain.Go.BlockBoxAt
import BtcLean.Impl.ISA.RV64.Chain.Model.BigBytes
import BtcLean.Impl.ISA.RV64.Chain.Model.RunsMerkle

/-!
  # The layout of a btcutil.Block in the simple program

  Checked claims:
  * `boxed_layout`: the bytes `boxedInput` and the structures btcutil.Tx behind the heap are
    a btcutil.Block with a complete list of transactions, empty caches and a limit.
  * `boxed_data`: the pointer to the wire.MsgBlock and the bytes of this structure.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open Go Wide

/-- The address of the pointers to the structures btcutil.Tx. -/
def linksAt (limit : Nat) : Nat := 0x0f001068 + (bigBytes 0x0f001068 limit).length

/-- The address of the wire.MsgBlock. -/
def msgAt (limit : Nat) (b : BtcLean.Block) : Nat := linksAt limit + 8 * b.txs.val.length

/-- The address of the stored bytes of the transactions. -/
def rawsAt (limit : Nat) (b : BtcLean.Block) : Nat :=
  msgAt limit b + (blockBytes (msgAt limit b) b).length

/-- The address of other inputs. -/
def restAt (limit : Nat) (b : BtcLean.Block) : Nat :=
  rawsAt limit b + (raws (rawsAt limit b) b.txs.val).length

/-- The structure btcutil.Block. Its slice of transactions is complete. -/
def blockBox (limit : Nat) (b : BtcLean.Block) : List (BitVec 8) :=
  le 8 (msgAt limit b) ++ (le 64 0 ++ (sliceBytes (linksAt limit) b.txs.val.length ++
    (le 1 1 ++ le 7 0)))

/-- The structure, the limit, the pointers, the block, the stored bytes and other inputs. -/
def boxedInput (limit : Nat) (b : BtcLean.Block) (more : List (BitVec 8)) : List (BitVec 8) :=
  blockBox limit b ++ (bigBytes 0x0f001068 limit ++ (boxLinks 0 b.txs.val.length ++
    (blockBytes (msgAt limit b) b ++ (raws (rawsAt limit b) b.txs.val ++ more))))

/-- The layout of a big integer has whole words. -/
theorem bigBytes_length (a v : Nat) : (bigBytes a v).length = 32 + 8 * digits v := by
  simp only [bigBytes, List.length_append, le_length, sliceBytes_length]
  omega

/-- The layout of a block ends with the transactions. -/
theorem Holds.bodies {S : Given} {a : Nat} {b : BtcLean.Block} (h : Holds S a (blockBytes a b)) :
    Holds S (a + 128 + 8 * b.txs.val.length)
      (Model.bodies txBytes (a + 128 + 8 * b.txs.val.length) b.txs.val) := by
  have one : (b.header.prevBlockHash.bytes.map UInt8.toBitVec).length = 32 := by
    rw [List.length_map]; exact b.header.prevBlockHash.2
  have two : (b.header.merkleRoot.bytes.map UInt8.toBitVec).length = 32 := by
    rw [List.length_map]; exact b.header.merkleRoot.2
  have last := h.right.right.right.right.right.right.right.right.right.right.right
  rw [heads_length (k := 8) fun _ _ => le_length] at last
  simpa only [one, two, le_length, sliceBytes_length, Nat.add_assoc, Nat.reduceAdd] using last

variable {S : Given} {limit : Nat} {b : BtcLean.Block} {more : List (BitVec 8)}

/-- The size of the inputs. -/
theorem boxedInput_length (limit : Nat) (b : BtcLean.Block) (more : List (BitVec 8)) :
    restAt limit b + more.length = 0x0f001000 + (boxedInput limit b more).length := by
  simp only [restAt, rawsAt, msgAt, linksAt, boxedInput, blockBox, List.length_append,
    boxLinks_length, le_length, sliceBytes_length]
  omega

/-- The parts of the inputs. -/
private theorem parts_at (held : Holds S 0x0f001000 (boxedInput limit b more)) :
    Holds S 0x0f001000 (blockBox limit b) ∧ Holds S 0x0f001068 (bigBytes 0x0f001068 limit) ∧
      Holds S (linksAt limit) (boxLinks 0 b.txs.val.length) ∧
      Holds S (msgAt limit b) (blockBytes (msgAt limit b) b) ∧
      Holds S (rawsAt limit b) (raws (rawsAt limit b) b.txs.val) ∧
      Holds S (restAt limit b) more := by
  have r1 := held.right
  have r2 := r1.right
  have r3 := r2.right
  have r4 := r3.right
  have box_length : (blockBox limit b).length = 104 := by
    simp [blockBox, sliceBytes_length]
  simp only [box_length, boxLinks_length] at r1 r2 r3 r4
  exact ⟨held.left, r1.left, r2.left, r3.left, r4.left, r4.right⟩

/-- The pointer to the block and the block. -/
theorem boxed_data (held : Holds S 0x0f001000 (boxedInput limit b more))
    (small : (boxedInput limit b more).length ≤ 0x100000) :
    S.data 0x0f001000#64 = BitVec.ofNat 64 (msgAt limit b) ∧ msgAt limit b % 8 = 0 ∧
      Holds S (msgAt limit b) (blockBytes (msgAt limit b) b) := by
  obtain ⟨first, _, _, msg, _⟩ := parts_at held
  have ends := boxedInput_length limit b more
  have sizes : linksAt limit = 0x0f001068 + (32 + 8 * digits limit) := by
    rw [linksAt, bigBytes_length]
  have at_c : msgAt limit b = linksAt limit + 8 * b.txs.val.length := rfl
  rw [restAt, rawsAt] at ends
  exact ⟨first.left.number (by decide) (by omega), by omega, msg⟩

/-- The inputs and the structures are a btcutil.Block and a limit. -/
theorem boxed_layout {serve : Word → State → State} (less : limit < 2 ^ 256)
    (few : b.txs.val.length ≤ 0x1000) (small : (boxedInput limit b more).length ≤ 0x100000)
    (held : Holds S 0x0f001000 (boxedInput limit b more))
    (part : ∀ x, BoxPart b.txs.val.length x → S.I x)
    (pins : Holds ⟨fun _ => True, S.start⟩ (0x1a000000 + 64 * 0)
      (boxBodies (msgAt limit b + 128 + 8 * b.txs.val.length) (rawsAt limit b) b.txs.val)) :
    BlockBoxAt (program serve) S 0x0f001000#64 b ∧
      (∀ i < b.txs.val.length, (boxList b.txs.val.length)[i]? =
        some (S.data (S.data (0x0f001000#64 + 72#64) + BitVec.ofNat 64 (8 * i)))) ∧
      List.Forall₂ (Caches (program serve) S.start []) (boxList b.txs.val.length) b.txs.val ∧
      (∃ d len cap, BigAt (program serve) S 0x0f001068#64 d len cap limit) ∧
      Holds S (restAt limit b) more := by
  have ends := boxedInput_length limit b more
  have sizes : linksAt limit = 0x0f001068 + (32 + 8 * digits limit) := by
    rw [linksAt, bigBytes_length]
  have at_c : msgAt limit b = linksAt limit + 8 * b.txs.val.length := rfl
  have at_e : rawsAt limit b = msgAt limit b + (blockBytes (msgAt limit b) b).length := rfl
  have at_r : restAt limit b = rawsAt limit b + (raws (rawsAt limit b) b.txs.val).length := rfl
  obtain ⟨data, even, _⟩ := boxed_data held small
  obtain ⟨first, big, array, msg, stored, rest⟩ := parts_at held
  obtain ⟨items, all⟩ := boxes_rows (serve := serve) part (by omega) b.txs.val 0 (linksAt limit)
    _ _ (by omega) (by omega) (by omega) (by omega) pins array msg.bodies stored
  have length : (blockBox limit b).length = 104 := by
    simp [blockBox, sliceBytes_length]
  have tail := first.right.right
  simp only [le_length, Nat.reduceAdd] at tail
  obtain ⟨links, slice⟩ := tail.left.slice (by omega) (by omega)
  have flag := tail.right.left.number (by decide) (by decide)
  simp only [sliceBytes_length, Nat.reduceAdd] at flag
  refine ⟨⟨first.shown (by decide) (by omega), first.within (by omega), ?_, ?_, slice, ?_, flag⟩,
    fun i lt => ?_, ?_, ⟨_, _, _, big.big (by decide) less.le⟩, rest⟩
  · exact tail.within (n := 25) (by simp [sliceBytes_length])
  · rw [data]
    exact msg.block b even
  · change Pointers (program serve) S _ (S.data (BitVec.ofNat 64 (0x0f001000 + 72))) _
    rw [links]
    exact items
  · have := (all i lt).1
    rw [BitVec.ofNat_add] at this
    change _ = some (S.data (S.data (BitVec.ofNat 64 (0x0f001000 + 72)) + _))
    rw [links, this, boxList, List.getElem?_map, List.getElem?_range lt, Nat.zero_add]
    rfl
  · refine List.forall₂_iff_get.mpr ⟨by simp [boxList], fun i lt lt' => ?_⟩
    have zero := (all i lt').2
    simp only [boxList, List.get_eq_getElem, List.getElem_map, List.getElem_range]
    rw [Nat.zero_add] at zero
    exact ⟨.inl (zero 0 (by decide)), .inl (zero 1 (by decide)), .inl (zero 2 (by decide))⟩

/-- The structures lie behind the heap. -/
theorem boxed_pins {parts : List (Word × Array (BitVec 8))} {n : Nat} {l : List (BitVec 8)}
    (few : n ≤ 0x40000) (len : l.length = 64 * n) :
    Holds ⟨fun _ => True, (boxed parts n l).start⟩ (0x1a000000 + 64 * 0) l := by
  refine ⟨by omega, fun j lt => ⟨trivial, ?_⟩⟩
  have at_ : (BitVec.ofNat 64 (0x1a000000 + 64 * 0 + j)).toNat = 0x1a000000 + j := by
    rw [BitVec.toNat_ofNat]
    omega
  dsimp only [boxed]
  rw [at_, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem lt, Option.getD_some]

end BtcLean.Impl.ISA.RV64.Chain.Model
