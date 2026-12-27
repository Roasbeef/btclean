import BtcLean.Impl.ISA.RV64.Chain.HoldSwap
import BtcLean.Impl.ISA.RV64.Chain.SaveLibrary

/-!
  # The storage of btcd's ProcessBlock

  Besides the best chain, the function gets the storage of the new block, of the block index and
  of the orphan pool.

  Checked claims:
  * `ProcessStore.rest`: a call that leaves this storage alone keeps it.
  * `ProcessStore.grow`: new hashes can join it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The new block is at `x`. The structures btcutil.Tx are at `bxs`, and the ranges `hs` have the
stored hashes. The map of the block index is in the ranges `ms`, and the orphan pool is in the
ranges `os`. -/
structure ProcessStore (G : Program) (S : Given) (H : HoldSite) (x : Word) (bxs : List Word)
    (hs ms os : List (Word × Nat)) : Prop where
  /-- The function reads these ranges so far, but it may write them. -/
  grants : Grants G S H (boxCells bxs ++ (hs ++ (ms ++ os)))
  /-- It has got them from its caller, or they are new. -/
  first : ∀ r ∈ boxCells bxs ++ (hs ++ (ms ++ os)), Fresh G H.entry.mem H.base H.old r
  /-- The fields of the block are not on the stack. -/
  off : Off G (x + 8#64, 64)
  /-- The function has got them from its caller. -/
  old : (x + 8#64, 64) ∈ H.old
  /-- The structures btcutil.Tx do not meet. -/
  pairs : (boxCells bxs).Pairwise Apart
  /-- They meet nothing else. -/
  away : ∀ r ∈ boxCells bxs, Away r (hs ++ (ms ++ os))
  /-- The hashes do not meet the maps. -/
  far : ∀ r ∈ hs, Away r (ms ++ os)
  /-- The map of the index does not meet the orphan pool. -/
  apart : ∀ r ∈ ms, Away r os

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n hs ms os ks new : List (Word × Nat)} {s : BestStore} {t x : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e : Nat} {q : Nat → Word} {m : Memory}
  {bxs : List Word}

/-- A call that leaves this storage alone keeps it. -/
theorem ProcessStore.rest (h : ProcessStore G S H x bxs hs ms os)
    (run : HoldRun G V C S H f n s t l W c depth e q m) :
    ProcessStore G S { H with base := m } x bxs hs ms os :=
  { h with
    first := fun r mem => Fresh.later (h.first r mem)
      (run.now.held r (List.mem_append_right _ (h.grants r mem).1)) .refl }

/-- New hashes join the storage of the block. -/
theorem ProcessStore.grow (h : ProcessStore G S H x bxs hs ms os)
    (grants : Grants G S { H with kept := ks, base := m }
      ((boxCells bxs ++ new) ++ (hs ++ (ms ++ os))))
    (first : ∀ r ∈ (boxCells bxs ++ new) ++ (hs ++ (ms ++ os)), Fresh G H.entry.mem m H.old r)
    (clear : ∀ r ∈ boxCells bxs, Away r new) (near : ∀ r ∈ new, Away r (ms ++ os)) :
    ProcessStore G S { H with kept := ks, base := m } x bxs (hs ++ new) ms os := by
  have sub {r : Word × Nat} (mem : r ∈ boxCells bxs ++ ((hs ++ new) ++ (ms ++ os))) :
      r ∈ (boxCells bxs ++ new) ++ (hs ++ (ms ++ os)) := by
    simp only [List.mem_append] at mem ⊢
    tauto
  refine ⟨fun r mem => grants r (sub mem), fun r mem => first r (sub mem), h.off, h.old, h.pairs,
    fun r mem u at_ => ?_, fun r mem => ?_, h.apart⟩
  · rcases List.mem_append.mp at_ with at_ | at_
    · exact (List.mem_append.mp at_).elim (fun at_ => h.away r mem u
        (List.mem_append_left _ at_)) (clear r mem u)
    · exact h.away r mem u (List.mem_append_right _ at_)
  · exact (List.mem_append.mp mem).elim (h.far r) (near r)

end BtcLean.Impl.ISA.RV64.Chain
