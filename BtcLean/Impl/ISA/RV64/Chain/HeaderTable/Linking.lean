import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.AddFrame
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.LinkSpace

/-!
  # The state before a new node becomes part of the header table on RV64

  Checked claims:
  * `Linking.space`: the links of the table and of the new node do not overlap.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The node at `x` has its hash code. The table with the array at `b` for `n` buckets does
not have the node yet. -/
structure Linking (p : Permissions) (lib : Library) (H : Heap (Data p)) (h b : Word) (n : Nat)
    (ks : List Word) (name : Word → Hash256) (x cell : Word) (r u : Nat → Word) (heap : Memory) :
    Prop where
  /-- The frame. -/
  frame : AddFrame p lib cell r heap
  /-- The table. -/
  table : TableAt p H h b n ks name heap
  /-- The table is not on the stack. -/
  gap : ∀ q ∈ (h, 56) :: tableParts h b n ks, Apart (r 2 - 4240#64, 4240) q
  /-- The node is a block. -/
  live : H.block heap x 200
  /-- It is apart from the table. -/
  nodeGap : ∀ q ∈ (h, 56) :: tableParts h b n ks, Apart (x, 200) q
  /-- It holds the block hash. -/
  key : Spells (x + 8#64) (name x).bytes heap
  /-- It holds the hash code. -/
  code : readLE heap (x + 192#64) 8 = hashCode (name x)
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 80#64
  /-- The table. -/
  u8 : u 8 = h
  /-- The word of the bucket. -/
  u11 : u 11 = b + BitVec.ofNat 64 (8 * bucketOf n (name x))
  /-- The array. -/
  u14 : u 14 = b
  /-- What this word holds. -/
  u15 : u 15 = bucketWord heap b (bucketOf n (name x))
  /-- The node. -/
  u18 : u 18 = x
  /-- The guard. -/
  u20 : u 20 = cell
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {h b x cell : Word} {n : Nat}
  {ks : List Word} {name : Word → Hash256} {r u : Nat → Word} {heap : Memory}

/-- The places of the links, with the new node. -/
theorem Linking.space (now : Linking p lib H h b n ks name x cell r u heap)
    (own : Owned p.readable p.writable 8 (x, 200))
    (stack : Apart (r 2 - 4240#64, 4240) (x, 200)) : LinkSpace p h b n (x :: ks) u := by
  have table := now.table
  have nodes (q : Word × Nat) (mem : q ∈ tableParts h b n ks) : Apart (x, 200) q :=
    now.nodeGap q (List.mem_cons_of_mem _ mem)
  refine ⟨now.frame.host.null, table.object, table.array, table.some, table.few, ?_, ?_, ?_⟩
  · intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · region
    · exact (table.nodes y mem).next
  · have old := table.apart
    simp only [tableParts, List.pairwise_cons, List.map_cons, List.mem_cons] at old nodes ⊢
    refine ⟨?_, ?_, fun q mem => nodes q (.inr (.inr mem)), old.2.2⟩
    · rintro q (rfl | rfl | mem)
      · exact old.1 _ (.inl rfl)
      · exact (nodes _ (.inl rfl)).symm
      · exact old.1 _ (.inr mem)
    · rintro q (rfl | mem)
      · exact (nodes _ (.inr (.inl rfl))).symm
      · exact old.2.1 _ mem
  · intro q mem
    have low : Part (u 2 - 4160#64, 4160) (r 2 - 4240#64, 4240) := by
      rw [now.u2, BitVec.sub_sub]
      exact .head (by decide)
    simp only [tableParts, List.map_cons, List.mem_cons] at mem
    rcases mem with rfl | rfl | rfl | mem
    · exact (now.gap _ (by simp [tableParts])).mono low
    · exact (now.gap _ (by simp [tableParts])).mono low
    · exact stack.mono low
    · exact (now.gap _ (by simp [tableParts, mem])).mono low

end BtcLean.Impl.ISA.RV64.Chain
