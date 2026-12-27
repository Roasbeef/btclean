import BtcLean.Impl.ISA.RV64.Chain.BtcdRootCalc
import BtcLean.Impl.ISA.RV64.Chain.Model.Boxed
import BtcLean.Impl.ISA.RV64.Chain.Model.ExistsBlock

/-!
  # The assumptions about btcd's merkle root can hold for any transactions

  This module puts pointers to structures btcutil.Tx at the address of the
  inputs. The transactions and their stored bytes follow. All caches are empty.

  Checked claims:
  * `runs_calcMerkleRoot`: CalcMerkleRoot returns the merkle root in a program
    that meets all assumptions at once.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open Go Wide
open BtcLean.Serialize (Codec)

/-- The address of the first transaction behind the pointers. -/
def firstTx (a : Nat) (txs : List Tx) : Nat := a + 8 * txs.length

/-- The address of the stored bytes behind the transactions. -/
def firstRaw (a : Nat) (txs : List Tx) : Nat :=
  firstTx a txs + (bodies txBytes (firstTx a txs) txs).length

/-- Pointers to the structures btcutil.Tx at `a`, the transactions and their stored bytes. -/
def boxInput (a : Nat) (txs : List Tx) : List (BitVec 8) :=
  boxLinks 0 txs.length ++ (bodies txBytes (firstTx a txs) txs ++ raws (firstRaw a txs) txs)

/-- The addresses of `n` structures btcutil.Tx. -/
def boxList (n : Nat) : List Word :=
  (List.range n).map fun i => BitVec.ofNat 64 (0x1a000000 + 64 * i)

/-- The caches of the structures and the arguments of a call do not overlap. -/
theorem boxCells_apart {n : Nat} (few : n ≤ 0x40000) (k : Nat) (small : k ≤ 0x1000) :
    ([(0x28000008#64, k)] ++ boxCells (boxList n)).Pairwise Apart := by
  have cell {i : Nat} (lt : i < n) {x : Word}
      (hit : Hits (BitVec.ofNat 64 (0x1a000000 + 64 * i) + 8#64, 24) x) :
      0x1a000000 + 64 * i + 8 ≤ x.toNat ∧ x.toNat < 0x1a000000 + 64 * i + 32 := by
    rw [show BitVec.ofNat 64 (0x1a000000 + 64 * i) + 8#64 =
      BitVec.ofNat 64 (0x1a000000 + 64 * i + 8) from (BitVec.ofNat_add ..).symm] at hit
    have := hits_nat hit (by omega)
    omega
  refine List.pairwise_cons.mpr ⟨fun s mem x hit other => ?_, ?_⟩
  · obtain ⟨b, one, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, two, rfl⟩ := List.mem_map.mp one
    have := cell (List.mem_range.mp two) other
    have hit : (x - 0x28000008#64).toNat < k := hit
    have := List.mem_range.mp two
    bv_omega
  · change (boxCells (boxList n)).Pairwise Apart
    rw [boxCells, boxList, List.map_map, List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun one two lt x hit other => ?_
    have := cell (List.mem_range.mp one) hit
    have := cell (List.mem_range.mp two) other
    omega

/-- The cells of the structures are not inputs, and they lie behind the heap. -/
theorem boxCells_free {n : Nat} (few : n ≤ 0x40000) {s : Word × Nat}
    (mem : s ∈ boxCells (boxList n)) {x : Word} (hit : Hits s x) :
    0x1a000000 ≤ x.toNat ∧ x.toNat < 0x1c000000 ∧ ¬BoxPart n x := by
  obtain ⟨b, one, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, two, rfl⟩ := List.mem_map.mp one
  have := List.mem_range.mp two
  rw [show BitVec.ofNat 64 (0x1a000000 + 64 * i) + 8#64 =
    BitVec.ofNat 64 (0x1a000000 + 64 * i + 8) from (BitVec.ofNat_add ..).symm] at hit
  have := hits_nat hit (by omega)
  exact ⟨by omega, by omega, fun part => by have := part.2.2; omega⟩

/-- The structures have 64 bytes each. -/
theorem boxBodies_length (c e : Nat) (txs : List Tx) :
    (boxBodies c e txs).length = 64 * txs.length := by
  induction txs generalizing c e with
  | nil => rfl
  | cons tx txs ih =>
    simp only [boxBodies, List.length_append, le_length, sliceBytes_length, ih, List.length_cons]
    omega

/-- The stored bytes contain each transaction. -/
theorem raws_length {e : Nat} {txs : List Tx} {tx : Tx} (mem : tx ∈ txs) :
    (Codec.encode tx).length ≤ (raws e txs).length := by
  unfold raws
  induction txs generalizing e with
  | nil => cases mem
  | cons head txs ih =>
    rw [bodies, List.length_append]
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [padded, List.length_append, List.length_map]
      omega
    · have := ih mem (e := e + (padded (Codec.encode head)).length)
      omega

/-- The cost of the merkle root in the simple program. -/
theorem calcCost_le {txs : List Tx} (few : txs.length ≤ 100)
    (size : (txs.map Tx.strippedSize).sum ≤ 0x100000) : calcCost simple txs ≤ 0x7000000 := by
  have ids : idsCost simple txs = 6 * 0x10000 * txs.length + 2 * (txs.map Tx.strippedSize).sum := by
    clear few size
    induction txs with
    | nil => rfl
    | cons tx txs ih =>
      have one : idCost simple tx = 4 * 0x10000 + 2 * tx.strippedSize := rfl
      have fee : simple.fee = 0x10000 := rfl
      rw [idsCost, List.map_cons, List.sum_cons, ← idsCost, ih, one, fee, List.map_cons,
        List.sum_cons, List.length_cons]
      omega
  have fee : simple.fee = 0x10000 := rfl
  rw [calcCost, storeCost, moveRoom, ids, fee]
  omega

/-- CalcMerkleRoot returns the merkle root in this program, for each such list. So its theorem
says something. -/
theorem runs_calcMerkleRoot (witness : Bool) (txs : List Tx) (filled : txs ≠ [])
    (few : txs.length ≤ 100) (small : (boxInput 0x0f001000 txs).length ≤ 0x100000)
    (size : (txs.map Tx.strippedSize).sum ≤ 0x100000) :
    ∃ (G : Program) (r : Nat → Word) (m : Memory) (bs : List Word),
      Leads G.p G.lib ⟨btcdRV64MerkleRootBase, r, m⟩ (Returned G ⟨btcdRV64MerkleRootBase, r, m⟩
        ([(r 2 + 8#64, 64)] ++ boxCells bs) (calcCost G txs) fun _ heap =>
          Symbolic.Bytes heap (r 2 + 8#64) (Merkle.root (leaves witness txs)).bytes) := by
  have small' : (boxInput 0x0f001000 txs).toArray.size ≤ 0x100000 := by simpa using small
  have fit := images_fit small'
  have pos := List.length_pos_iff.mpr filled
  have frozen := boxed_frozen (parts := parts (boxInput 0x0f001000 txs).toArray) (n := txs.length)
    (l := boxBodies (firstTx 0x0f001000 txs) (firstRaw 0x0f001000 txs) txs)
  have more := boxed_extend (n := txs.length)
    (l := boxBodies (firstTx 0x0f001000 txs) (firstRaw 0x0f001000 txs) txs) fit
  have ready := boxed_ready (serve := fun pc => (table.lookup pc).getD id) (n := txs.length)
    (l := boxBodies (firstTx 0x0f001000 txs) (firstRaw 0x0f001000 txs) txs)
    (r := fun k => if k = 2 then 0x28000000#64 else if k = 27 then 0x0f000000#64 else
      if k = 10 then input else if k = 11 then BitVec.ofNat 64 txs.length else
        if k = 13 then if witness then 1#64 else 0#64 else 0#64)
    (rs := [(0x28000008#64, 64)] ++ boxCells (boxList txs.length)) (depth := 0x1000 + 504)
    (cost := calcCost simple txs) fit guard_mem (by omega)
    (show (0 : Word).toNat % 2 = 0 by decide) rfl
    ⟨show 0x20000000 + (0x1000 + 504) ≤ 0x28000000 by decide,
      show 0x28000000 ≤ 0x30000000 by decide, show 0x28000000 % 8 = 0 by decide⟩
    (fun s mem x hit => by
      rcases List.mem_append.mp mem with mem | mem
      · obtain rfl := List.mem_singleton.mp mem
        have hit : (x - 0x28000008#64).toNat < 64 := hit
        left
        change 0x28000000 ≤ _ ∧ _
        bv_omega
      · exact .inr (.inl (boxCells_free (by omega) mem hit)))
    (boxCells_apart (by omega) 64 (by decide)) ((calcCost_le few size).trans (by decide))
  generalize shape : boxed (parts (boxInput 0x0f001000 txs).toArray) txs.length
    (boxBodies (firstTx 0x0f001000 txs) (firstRaw 0x0f001000 txs) txs) = S at *
  have held := Holds.extend (Holds.input_bytes small) more
  have links := held.left
  have rest := held.right
  rw [boxLinks_length] at rest
  have msgs := rest.left
  have raws := rest.right
  have pins : Holds ⟨fun _ => True, S.start⟩ (0x1a000000 + 64 * 0)
      (boxBodies (firstTx 0x0f001000 txs) (firstRaw 0x0f001000 txs) txs) := by
    refine ⟨by rw [boxBodies_length]; omega, fun j lt => ⟨trivial, ?_⟩⟩
    have lt' := lt
    rw [boxBodies_length] at lt'
    have at_ : (BitVec.ofNat 64 (0x1a000000 + 64 * 0 + j)).toNat = 0x1a000000 + j := by
      rw [BitVec.toNat_ofNat]
      omega
    dsimp only
    rw [← shape]
    dsimp only [boxed]
    rw [at_, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem lt, Option.getD_some]
  obtain ⟨items, all⟩ := boxes_rows (serve := fun pc => (table.lookup pc).getD id)
    (fun x part => by rw [← shape]; exact .inr part) (by omega) txs 0 0x0f001000 _ _
    (by decide) (by rw [firstTx]; omega) (by rw [firstRaw, firstTx]; omega) (by omega) pins links
    msgs raws
  refine ⟨simple, _, S.start, boxList txs.length, (leads_calcMerkleRoot (witness := witness)
    simple_runtime simple_messageLibrary (BtcdTypes.extend (types_loaded small') more)
    (MerkleTypes.extend (merkleTypes_loaded small') more)
    ⟨show 0x5c73a2 % 1 = 0 by decide, show 0x5c73a2 + 256 ≤ 2 ^ 64 by decide, fun _ _ => trivial⟩
    ((jumps_linked small').frozen frozen) ((merkle_linked small').frozen frozen)
    ((sizes_linked small').frozen frozen) ready
    ⟨⟨show 0x28000008 % 8 = 0 by decide, show 0x28000008 + 64 ≤ 2 ^ 64 by decide,
      fun _ _ => trivial⟩, show 0x28000008 + 64 ≤ 2 ^ 64 by decide, fun i lt => ?_⟩ items
    (fun i lt => ?_) rfl rfl pos (by omega) (fun tx mem => ⟨?_, ?_⟩) ?_).mono fun t h =>
      { h with out := h.out.choose_spec.2 }⟩
  · change 0x0f001000 ≤ (0x28000008#64 + BitVec.ofNat 64 i).toNat
    dsimp only at lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · have := (all i lt).1
    rw [BitVec.ofNat_add] at this
    change _ = some (S.data (input + _))
    rw [this, boxList, List.getElem?_map, List.getElem?_range lt, Nat.zero_add]
    rfl
  · have := List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f := Tx.strippedSize) mem)
    omega
  · have := raws_length mem (e := firstRaw 0x0f001000 txs)
    simp only [boxInput, List.length_append] at small
    omega
  · refine List.forall₂_iff_get.mpr ⟨by simp [boxList], fun i lt lt' => ?_⟩
    have zero := (all i lt').2
    simp only [boxList, List.get_eq_getElem, List.getElem_map, List.getElem_range]
    rw [Nat.zero_add] at zero
    exact ⟨.inl (zero 0 (by decide)), .inl (zero 1 (by decide)), .inl (zero 2 (by decide))⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
