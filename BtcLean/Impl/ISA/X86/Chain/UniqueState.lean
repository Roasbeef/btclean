import BtcLean.Impl.ISA.X86.Chain.BtcdBlockMap

/-!
  # The loop over the ids in btcd's checkBlockSanity on x86-64

  The function puts the ids of the transactions into a map. This structure
  describes the state of the frame, of the caches and of the map in the loop.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given SetView Pool boxCells)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The state of the loop. The map has the keys `K` and uses the new objects `ms`.
It can still grow to `N` keys. After that, the heap has room for `e` bytes. -/
structure UniqueState (G : Program) (S : Given) (V : SetView) (c : SanityCall) (a : Word)
    (N : Nat) (K : Finset (List (BitVec 8))) (more ms : List (Word × Nat)) (taken e : Nat)
    (q : Nat → Word) (heap : Memory) : Prop where
  /-- The state of the frame and of the caches. -/
  st : SanityState G S c more (e + (V.total N - taken)) q heap
  /-- The slice of the structures btcutil.Tx. -/
  slots : SanitySlots c a heap
  /-- The objects of the map. -/
  pool : Pool G.base S c.A (c.u 4 + 18446744073709551032#64)
    ((c.u 4, 8) :: sanityRanges (c.u 4)) ms heap
  /-- They do not meet the caches. -/
  cross : ∀ s ∈ ms, Away s (boxCells c.bs ++ (c.hs ++ more))
  /-- The map. -/
  map : V.holds 0xa03240#64 heap (c.u 4 + 18446744073709551560#64) (mapRanges (c.u 4) ++ ms) K taken

/-- Less room on the heap. -/
theorem SanityState.less {G : Program} {S : Given} {c : SanityCall} {more : List (Word × Nat)}
    {k e : Nat} {q : Nat → Word} {heap : Memory} (st : SanityState G S c more k q heap)
    (le : e ≤ k) : SanityState G S c more e q heap :=
  have same {l : List (Word × Nat)} : Covered l l := fun s mem => ⟨s, mem, .refl⟩
  { st with now := st.now.less same same same le_rfl le }

/-- Prove that a map stays the same after stores to these other parts of the frame. -/
macro (name := uniqueMapTactic) "unique_map " sets:ident pool:ident map:ident " at " l:term :
    tactic => `(tactic|
    (refine pool_map $pool $sets $map (l₂ := $l) (by region) (by region) ?_
     simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
     try (repeat' apply And.intro) <;> region))

end BtcLean.Impl.ISA.X86.Chain
