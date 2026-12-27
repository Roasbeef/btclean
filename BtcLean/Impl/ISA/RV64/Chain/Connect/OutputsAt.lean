import BtcLean.Impl.ISA.RV64.Chain.Coins.TempCoin

/-!
# A block with outputs

The data for the script checks of a transaction has a copy of the outputs that the transaction
spends. An output has 40 bytes, the amount and the script object.

Checked claims:

* `OutputsAt.through`: the outputs survive a step that is apart from them.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {b : Word} {outs : List (List UInt8 × Word)}
  {F T : List (Word × Nat)} {R : Memory → Nat → Prop} {k : Nat} {m heap : Memory}

/-- The ranges of the outputs: their block, and the blocks of the scripts. An output is given by
the bytes of its script and their address. -/
def outputRanges (b : Word) (outs : List (List UInt8 × Word)) : List (Word × Nat) :=
  (b, 40 * outs.length) :: outs.flatMap fun out => scriptBlock out.2 out.1.length

/-- The block at `b` holds outputs with the scripts `outs`. -/
structure OutputsAt (p : Permissions) (H : Heap (Data p)) (b : Word)
    (outs : List (List UInt8 × Word)) (m : Memory) : Prop where
  /-- There is an output. -/
  some : 0 < outs.length
  /-- The block. -/
  live : H.block m b (40 * outs.length)
  /-- It is not at the null address. -/
  nonzero : b ≠ 0#64
  /-- The program may use it. -/
  own : Owned p.readable p.writable 8 (b, 40 * outs.length)
  /-- It is not larger than a request may be. -/
  small : 40 * outs.length ≤ largeLimit
  /-- The scripts. -/
  rows : ∀ j, ∀ lt : j < outs.length,
    TempScript p H (b + BitVec.ofNat 64 (40 * j + 8)) outs[j].1 outs[j].2 m
  /-- Their blocks are not at the null address. -/
  valid : ∀ out ∈ outs, ∀ q ∈ scriptBlock out.2 out.1.length, q.1 ≠ 0#64
  /-- The blocks are apart from each other. -/
  gaps : (outputRanges b outs).Pairwise Apart

/-- The outputs survive a step that is apart from them. -/
theorem OutputsAt.through (h : OutputsAt p H b outs m) (step : Through H R F T k m heap)
    (off : ∀ g ∈ outputRanges b outs, ∀ q ∈ F ++ T, Apart q g) : OutputsAt p H b outs heap := by
  obtain ⟨some, live, nonzero, own, small, rows, valid, gaps⟩ := h
  have block := off _ (.head _)
  refine ⟨some, ?_, nonzero, own, small, fun j lt => ?_, valid, gaps⟩
  · refine step.blocks _ _ (by omega) nonzero live (outside_apart (a := b) (n := 40 * outs.length)
      (fun f mem => block f (List.mem_append_left _ mem)) ?_)
    rw [Hits, BitVec.sub_self]
    change 0 < 40 * outs.length
    omega
  · have part : Part (b + BitVec.ofNat 64 (40 * j + 8), 32) (b, 40 * outs.length) :=
      part_slice (by omega)
    exact (rows j lt).through (taken_part (Heap.block_owned live) part) step
      (fun q mem => (block q mem).mono_right part) (fun g mem => off g (.tail _
        (List.mem_flatMap.mpr ⟨_, List.getElem_mem lt, mem⟩))) (valid _ (List.getElem_mem lt))

end BtcLean.Impl.ISA.RV64.Chain
