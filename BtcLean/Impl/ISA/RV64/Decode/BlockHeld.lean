import BtcLean.Impl.ISA.RV64.Decode.BlockFrame
import BtcLean.Impl.ISA.RV64.Decode.BlockVars
import BtcLean.Impl.ISA.RV64.Decode.TxDecode

/-!
  # What the loop in btcd's block reader owns

  Checked claims:

  * `BlockHeld.off`: the runtime does not own the objects of the function.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The ranges that the function writes itself: the array of `n` transactions at `d`, the script
buffer at `a`, the small buffer at `p`, its frame, and the ranges from its caller. -/
abbrev blockOwn (r : Nat → Word) (p a d : Word) (n : Nat) : List (Word × Nat) :=
  (d, 8 * n) :: (a, 72) :: (p, 8) :: blockFrame r :: blockRanges r

/-- The function has the script buffer `s` at `a` and the objects `N`. The call began in the memory
`m₀`. The caller of the state `A` allows that the ranges `given` are no longer in use at the
end. -/
structure BlockHeld (G : Program) (S : Given) (r : Nat → Word) (m₀ : Memory) (A : Activation)
    (given : List (Word × Nat)) (p a d : Word) (n : Nat) (s : Arena) (N : List (Word × Nat))
    (k : Nat) (heap : Memory) : Prop where
  /-- The function runs. -/
  now : Now G S A (r 2 + 18446744073709551320#64) (blockDepth G) (blockOwn r p a d n)
    (blockOwn r p a d n) [] k heap
  /-- It owns the chunks of the script buffer and the objects of the transactions. -/
  hold : Pool G S A (r 2 + 18446744073709551320#64) (blockOwn r p a d n) (arenaRanges s ++ N) heap
  /-- They do not meet. -/
  pairs : (arenaRanges s ++ N).Pairwise Apart
  /-- All objects are new. -/
  fresh : ∀ q ∈ (d, 8 * n) :: (a, 72) :: (p, 8) :: (arenaRanges s ++ N), Fresh G m₀ heap [] q
  /-- What was in use at the start of the call is still in use in the state `A`. -/
  first : ∀ x, G.heap.live m₀ x → G.heap.live A.mem x
  /-- The function may give its buffers away. -/
  cover : ∀ x, G.heap.live A.mem x → ISA.Outside given x →
    ISA.Outside (arenaRanges s ++ [(a, 72), (p, 8)]) x
  /-- The variables. -/
  vars : BlockFrame G S r p heap
  /-- The variables of the loop. -/
  loop : BlockVars r a n heap
  /-- The script buffer. -/
  arena : ArenaAt G heap a s
  /-- Its chunks. -/
  chunks : ∀ c ∈ s.chunks, ∃ i, ChunkAt G heap c i
  /-- The function may write the small buffer. -/
  buf : Owned G.p.readable G.p.writable 1 (p, 8)
  /-- It may write the array. -/
  slots : Owned G.p.readable G.p.writable 8 (d, 8 * n)
  /-- The small buffer meets no other range. -/
  apart₁ : Away (p, 8) (blockFrame r :: blockRanges r)
  /-- The script buffer meets no other range. -/
  apart₂ : Away (a, 72) ((p, 8) :: blockFrame r :: blockRanges r)
  /-- The array meets no other range. -/
  apart₃ : Away (d, 8 * n) ((a, 72) :: (p, 8) :: blockFrame r :: blockRanges r)

variable {G : Program} {S : Given} {r : Nat → Word} {m₀ : Memory} {A : Activation}
  {given : List (Word × Nat)} {p a d : Word} {n : Nat} {s : Arena} {N : List (Word × Nat)}
  {k : Nat} {heap : Memory}

/-- The runtime does not own the objects of the function. -/
theorem BlockHeld.off (h : BlockHeld G S r m₀ A given p a d n s N k heap) (world : World G S m₀) :
    ∀ q ∈ (d, 8 * n) :: (a, 72) :: (p, 8) :: (arenaRanges s ++ N), Off G q := fun q mem =>
  (h.fresh q mem).off world fun _ mem => nomatch mem

end BtcLean.Impl.ISA.RV64.Decode
