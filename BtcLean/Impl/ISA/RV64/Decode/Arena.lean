import BtcLean.Impl.ISA.RV64.Decode.Chunk

/-!
  # The values of a script buffer

  A script buffer of btcd has a list of chunks. It serves requests from the last
  chunk. The sizes of the chunks grow.

  Checked claims:

  * `climbs_few`: such a list has at most four chunks.
  * `climbs_last`: the last chunk is the largest one.
  * `climb_step`: the budget for all larger chunks pays for the next chunk.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word)
open Go

/-- The values of the structure scriptArena. -/
structure Arena where
  /-- The array of pointers to the chunks. -/
  array : Word
  /-- The number of pointers that fit into the array. -/
  room : Nat
  /-- The chunks. -/
  chunks : List Chunk
  /-- The bytes of the current chunk. -/
  data : Word
  /-- The size of the current chunk. -/
  size : Nat
  /-- The offset of the free part of the current chunk. -/
  off : Nat
  /-- The number of all bytes in use. -/
  used : Nat

/-- The free part of the current chunk. -/
def Arena.free (s : Arena) : Word × Nat := (s.data + BitVec.ofNat 64 s.off, s.size - s.off)

/-- The chunks have increasing sizes, and each size is one of the four. -/
def Climbs (cs : List Chunk) : Prop :=
  cs.Pairwise (fun c d => c.size < d.size) ∧ ∀ c ∈ cs, ∃ i < 4, c.size = chunkSize i

/-- The heap that the chunk of the class `i` and its place in the array can cost. -/
def chunkCost (G : Program) (i : Nat) : Nat := 2 * G.fee + 2 * chunkSize i + 160

/-- The heap that all chunks can cost that are larger than `size`. -/
def climb (G : Program) (size : Nat) : Nat :=
  (if size < chunkSize 0 then chunkCost G 0 else 0) +
    (if size < chunkSize 1 then chunkCost G 1 else 0) +
      (if size < chunkSize 2 then chunkCost G 2 else 0) +
        if size < chunkSize 3 then chunkCost G 3 else 0

/-- The budget pays for the next chunk. -/
theorem climb_step {G : Program} {size i : Nat} (few : i < 4) (larger : size < chunkSize i) :
    chunkCost G i + climb G (chunkSize i) ≤ climb G size := by
  unfold climb
  interval_cases i <;> simp only [chunkSize] at larger ⊢ <;> split_ifs <;> omega

/-- There are at most four chunks. -/
theorem climbs_few {cs : List Chunk} (h : Climbs cs) : cs.length ≤ 4 := by
  have one : (cs.map Chunk.size).Nodup :=
    (List.pairwise_map.mpr h.1).imp fun lt => Nat.ne_of_lt lt
  have sub : cs.map Chunk.size ⊆ (List.range 4).map chunkSize := fun x mem => by
    obtain ⟨c, at_, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, few, eq⟩ := h.2 c at_
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr few, eq.symm⟩
  simpa using (one.subperm sub).length_le

/-- The last chunk is the largest one. -/
theorem climbs_last {cs : List Chunk} {c : Chunk} (h : Climbs cs) (last : cs.getLast? = some c) :
    ∀ d ∈ cs, d.size ≤ c.size := by
  obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
  intro d mem
  rcases List.mem_append.mp mem with mem | mem
  · exact ((List.pairwise_append.mp h.1).2.2 d mem c (.head _)).le
  · rw [List.mem_singleton.mp mem]

/-- A larger chunk joins the list. -/
theorem climbs_snoc {cs : List Chunk} {c : Chunk} {i : Nat} (h : Climbs cs)
    (more : ∀ d ∈ cs, d.size < c.size) (few : i < 4) (size : c.size = chunkSize i) :
    Climbs (cs ++ [c]) :=
  ⟨List.pairwise_append.mpr ⟨h.1, List.pairwise_singleton _ _, fun d mem e one => by
    rw [List.mem_singleton.mp one]
    exact more d mem⟩, fun d mem => (List.mem_append.mp mem).elim (h.2 d) fun one => by
      rw [List.mem_singleton.mp one]
      exact ⟨i, few, size⟩⟩

end BtcLean.Impl.ISA.RV64.Decode
