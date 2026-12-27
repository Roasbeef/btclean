import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.LinkSpace
import BtcLean.Impl.ISA.X86.Chain.HeaderTable.GrowFrame

/-!
  # The state before a new node becomes part of the header table on x86-64

  Checked claims:
  * `Linking.space`: the links of the table and of the new node do not overlap.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The node at `x` has its hash code. The table with the array at `b` for `n` buckets does
not have the node yet. The function was entered with the registers `r` and the memory `m`. -/
structure Linking (p : Permissions) (H : Heap (UserData p)) (h b : Word) (n : Nat)
    (ks : List Word) (name : Word → Hash256) (x fs : Word) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  frame : GrowFrame p fs r m heap
  /-- The table. -/
  table : TableAt (user p) H h b n ks name heap
  /-- The table is not on the stack. -/
  gap : ∀ q ∈ (h, 56) :: tableParts h b n ks, Apart (r 4 - 4232#64, 4240) q
  /-- The node is a block. -/
  live : H.block heap x 200
  /-- It is apart from the table. -/
  nodeGap : ∀ q ∈ (h, 56) :: tableParts h b n ks, Apart (x, 200) q
  /-- It holds the block hash. -/
  key : Spells (x + 8#64) (name x).bytes heap
  /-- It holds the hash code. -/
  code : readLE heap (x + 192#64) 8 = hashCode (name x)
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 56#64
  /-- The table. -/
  u3 : u 3 = h
  /-- The word of the bucket. -/
  u1 : u 1 = b + BitVec.ofNat 64 (8 * bucketOf n (name x))
  /-- The array. -/
  u6 : u 6 = b
  /-- What this word holds. -/
  u0 : u 0 = bucketWord heap b (bucketOf n (name x))
  /-- The node. -/
  u5 : u 5 = x
  /-- The direction flag is clear. -/
  forward : Forward u
  /-- The registers that the function does not use. -/
  kept : Keeps [14, 15] u r

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {h b x fs : Word} {n : Nat}
  {ks : List Word} {name : Word → Hash256} {r u : Nat → Word} {m heap : Memory}

/-- The places of the links, with the new node. -/
theorem Linking.space (now : Linking p H h b n ks name x fs r m u heap) (host : Host p lib fs)
    (own : Owned (reads p) (writes p) 8 (x, 200))
    (stack : Apart (r 4 - 4232#64, 4240) (x, 200)) :
    LinkSpace (user p) h b n (x :: ks) fun _ => r 4 + 8#64 := by
  have table := now.table
  have nodes (q : Word × Nat) (mem : q ∈ tableParts h b n ks) : Apart (x, 200) q :=
    now.nodeGap q (List.mem_cons_of_mem _ mem)
  refine ⟨fun zero => host.null zero.2, table.object, table.array, table.some, table.few, ?_, ?_,
    ?_⟩
  · intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (show Owned (reads p) (writes p) 8 (y, 8) by region)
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
    have low : Part (r 4 + 8#64 - 4160#64, 4160) (r 4 - 4232#64, 4240) := by region
    simp only [tableParts, List.map_cons, List.mem_cons] at mem
    rcases mem with rfl | rfl | rfl | mem
    · exact (now.gap _ (by simp [tableParts])).mono low
    · exact (now.gap _ (by simp [tableParts])).mono low
    · exact stack.mono low
    · exact (now.gap _ (by simp [tableParts, mem])).mono low

end BtcLean.Impl.ISA.X86.Chain
