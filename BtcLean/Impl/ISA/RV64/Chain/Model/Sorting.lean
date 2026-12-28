import BtcLean.Impl.ISA.RV64.Chain.Go.SortLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.Digits
import BtcLean.Impl.ISA.RV64.Chain.Model.Runtime

/-!
  # Sorting in the simple library

  Checked claims:
  * `sortLibrary`: the simple library meets the contracts of the functions that
    sort block times.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- `convTslice` copies the three words of a slice to a new object. -/
def boxSlice (s : State) : State :=
  ⟨s.regs 1, fun k => if k = 10 then next s.mem else s.regs k,
    take s.mem 24 fun i => BitVec.ofNat 8
      (((s.regs 10).toNat + 2 ^ 64 * (s.regs 11).toNat + 2 ^ 128 * (s.regs 12).toNat) / 256 ^ i)⟩

/-- The `n` words at `d`. -/
def words (m : Memory) (d : Word) (n : Nat) : List Word :=
  (List.range n).map fun i => readLE m (d + BitVec.ofNat 64 (8 * i)) 8

/-- The words in the order of their signed values. -/
def sorted (m : Memory) (d : Word) (n : Nat) : List Word :=
  (words m d n).insertionSort fun x y => x.toInt ≤ y.toInt

/-- `sort.Sort` writes the words back in order. -/
def sortWords (s : State) : State :=
  let d := readLE s.mem (s.regs 11) 8
  let n := (readLE s.mem (s.regs 11 + 8#64) 8).toNat
  ⟨s.regs 1, s.regs, fun x =>
    if (x - d).toNat < 8 * n then
      BitVec.ofNat 8 (((sorted s.mem d n)[(x - d).toNat / 8]?.getD 0#64).toNat /
        256 ^ ((x - d).toNat % 8))
    else s.mem x⟩

private instance : Std.Total fun x y : Word => x.toInt ≤ y.toInt := ⟨fun _ _ => le_total _ _⟩

private instance : IsTrans Word fun x y => x.toInt ≤ y.toInt := ⟨fun _ _ _ => le_trans⟩

variable {serve : Word → State → State} {m : Memory} {a d : Word} {n i : Nat}

private theorem read_bytes {v : Nat} (at_ : ∀ j < 8, m (a + BitVec.ofNat 64 j) =
    BitVec.ofNat 8 (v / 256 ^ j)) : readLE m a 8 = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [readLE_toNat _ _ (by decide), number_bytes at_, BitVec.toNat_ofNat]
  rfl

private theorem sorted_length : (sorted m d n).length = n := by
  rw [sorted, List.length_insertionSort, words, List.length_map, List.length_range]

private theorem sorted_read (small : n ≤ 4096) (lt : i < n) {heap : Memory}
    (at_ : ∀ x, heap x = if (x - d).toNat < 8 * n then
      BitVec.ofNat 8 (((sorted m d n)[(x - d).toNat / 8]?.getD 0#64).toNat /
        256 ^ ((x - d).toNat % 8)) else m x) :
    readLE heap (d + BitVec.ofNat 64 (8 * i)) 8 =
      (sorted m d n)[i]'(by rw [sorted_length]; exact lt) := by
  have inside : i < (sorted m d n).length := by rw [sorted_length]; exact lt
  refine (read_bytes (v := ((sorted m d n)[i]).toNat) fun j less => ?_).trans
    (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have off : (d + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j - d).toNat = 8 * i + j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat]
    omega
  rw [at_, off, ite_eq_left (by omega), show (8 * i + j) / 8 = i by omega,
    show (8 * i + j) % 8 = j by omega, List.getElem?_eq_getElem inside, Option.getD_some]

/-- The simple library meets the contracts. -/
theorem sortLibrary (one : serve 0x7a468#64 = boxSlice) (two : serve 0x174e08#64 = sortWords) :
    SortLibrary (program serve) where
  convSlice S r m ready _ := by
    refine (leads_take one rfl ready (show 24 + 7 ≤ 0x10000 by decide) (al := 8) rfl).mono
      fun t h => { h with out := ?_ }
    obtain ⟨fresh, own, bytes⟩ := h.out
    dsimp only at bytes
    have x := (r 10).isLt
    have y := (r 11).isLt
    have z := (r 12).isLt
    refine ⟨fresh, own, ?_, ?_, ?_⟩
    · rw [read_bytes fun j lt => bytes j (by omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      omega
    · rw [read_bytes (v := (r 11).toNat + 2 ^ 64 * (r 12).toNat) fun j lt => ?_]
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat]
        omega
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add, bytes _ (by omega), pow_add,
          ← Nat.div_div_eq_div_mul]
        congr 2
        omega
    · rw [read_bytes (v := (r 12).toNat) fun j lt => ?_]
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat]
        omega
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add, bytes _ (by omega), pow_add,
          ← Nat.div_div_eq_div_mul]
        congr 2
        omega
  sortTimes S r m d n ready _ _ data size few _ := by
    have count : (readLE m (r 11 + 8#64) 8).toNat = n := by
      rw [size, BitVec.toNat_ofNat]
      omega
    have eq : sortWords ⟨0x174e08#64, r, m⟩ = ⟨r 1, r, fun x =>
        if (x - d).toNat < 8 * n then
          BitVec.ofNat 8 (((sorted m d n)[(x - d).toNat / 8]?.getD 0#64).toNat /
            256 ^ ((x - d).toNat % 8)) else m x⟩ := by
      simp only [sortWords, data, count]
    have grows : Grows (r 2) [(r 2 + 8#64, 16), (d, 8 * n)] 0 m fun x =>
        if (x - d).toNat < 8 * n then
          BitVec.ofNat 8 (((sorted m d n)[(x - d).toNat / 8]?.getD 0#64).toNat /
            256 ^ ((x - d).toNat % 8)) else m x := by
      refine .stores (serve := serve) (S := S) (w := [(d, 8 * n)]) (fun x off => ?_)
        (fun s mem => ?_) fun s mem => ?_
      · exact ite_eq_right (outside_iff.mp off _ (.head _))
      · obtain rfl := List.mem_singleton.mp mem
        exact ready.able _ (.tail _ (.head _))
      · obtain rfl := List.mem_singleton.mp mem
        exact .tail _ (.head _)
    refine leads_serve two ?_ ?_
    · rw [eq]
      exact grows.frozen
    · rw [eq]
      refine (grows.le (Nat.zero_le _)).returned rfl rfl ?_
      have result : signedWords (fun x => if (x - d).toNat < 8 * n then
          BitVec.ofNat 8 (((sorted m d n)[(x - d).toNat / 8]?.getD 0#64).toNat /
            256 ^ ((x - d).toNat % 8)) else m x) d n = (sorted m d n).map BitVec.toInt := by
        refine List.ext_getElem (by rw [signedWords_length, List.length_map, sorted_length])
          fun i lt _ => ?_
        rw [signedWords_length] at lt
        rw [List.getElem_map, ← sorted_read few lt fun _ => rfl]
        simp only [signedWords, List.getElem_map, List.getElem_range]
      rw [result]
      refine ⟨?_, ?_⟩
      · refine ((List.perm_insertionSort _ _).map _).trans (.of_eq ?_)
        rw [words, List.map_map]
        rfl
      · exact List.pairwise_map.mpr (List.pairwise_insertionSort _ _)

end BtcLean.Impl.ISA.RV64.Chain.Model
