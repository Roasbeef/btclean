import BtcLean.Impl.ISA.RV64.Parse.RowsLoop

/-!
  # Steps on the used stack in a loop that reads records on RV64

  Checked claims:
  * `RowsLoop.still`: the facts of the loop survive a step that changes only the
    stack below the saved registers.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d : Word}
  {size low deep n k w c cap : Nat} {bs rest : List UInt8} {m heap out : Memory}
  {r : Nat → Word} {α : Type} [Codec α] {L : RowLayout α} {xs : List α}

/-- A step on the used stack. -/
theorem RowsLoop.still (s : RowsLoop p lib H cell kind v L r m a b h size low deep w n bs d cap c
      xs k rest heap) (site : ReaderSite p r a b h size deep 24)
    (owns : ReaderOwns H r a b h size deep 24 m) (fit : low + 120 = deep) (small : deep < 2 ^ 63)
    (room : xs.length ≤ cap) (env : ParseHost p lib H cell kind v out)
    (step : Since H [] [(r 2 - BitVec.ofNat 64 deep, low)] 0 heap out) :
    RowsLoop p lib H cell kind v L r m a b h size low deep w n bs d cap c xs k rest out := by
  have ⟨_, frame, feed, pair, since, block, first, last, stop, rows, progress⟩ := s
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have upper : r 2 - 120#64 = r 2 - BitVec.ofNat 64 deep + BitVec.ofNat 64 low := by
    subst fit
    rw [BitVec.ofNat_add]
    generalize BitVec.ofNat 64 low = y
    bv_omega
  have lower : Part (r 2 - BitVec.ofNat 64 deep, low) (r 2 - BitVec.ofNat 64 deep, deep) := by
    simpa using part_slice (a := r 2 - BitVec.ofNat 64 deep) (n := deep) (o := 0) (k := low)
      (by omega)
  have top : Part (r 2 - 120#64, 120) (r 2 - BitVec.ofNat 64 deep, deep) := by
    rw [upper]
    exact part_slice (by omega)
  have halves : Apart (r 2 - BitVec.ofNat 64 deep, low) (r 2 - 120#64, 120) := by
    have := (slice_apart (a := r 2 - BitVec.ofNat 64 deep) (o := 0) (k := low) (q := low) (j := 120)
      (by omega) (by omega)).symm
    rw [upper]
    simpa using this
  have offBlock := ((block.apart owns.stack).mono_right lower).symm
  have old : Part (d, L.step * xs.length) (d, L.step * cap) :=
    .head (Nat.mul_le_mul_left _ room)
  have saved := step.copy (taken_part (since.owned owns.stack) top) (by simpa using halves)
  have header := step.copy (since.owned owns.object) (by simpa using three.mono lower)
  have records := step.copy (taken_part block.taken old) (by simpa using offBlock.mono_right old)
  refine ⟨env, frame.copied saved, feed.since step (by simpa using one.mono lower)
    (by simpa using two.mono lower), pair.since step (by simpa using four.mono lower),
    (since.inside step (by simpa [Covered] using .inr (.inr lower))), block.since step, by rv_fact,
    by rv_fact, by rv_fact, rows.since step ?_ records, progress⟩
  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact fun y hit => .inl (owns.stack.hit (r := (_, _)) (lower y hit))

end BtcLean.Impl.ISA.RV64.Parse
