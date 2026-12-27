import BtcLean.Impl.ISA.X86.Parse.RowsLoop

/-!
  # Steps on the used stack in a loop that reads records on x86-64

  Checked claims:
  * `RowsLoop.still`: the facts of the loop survive a step that changes only the
    stack below the saved registers.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since part_slice slice_apart taken_part)
open BtcLean.Impl.ISA.RV64.Parse (RowLayout)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d : Word}
  {size low deep full n k w c cap : Nat} {bs rest : List UInt8} {m heap out : Memory}
  {r : Nat → Word} {α : Type} [Codec α] {L : RowLayout α} {xs : List α}

/-- A step on the used stack. -/
theorem RowsLoop.still (s : RowsLoop p lib H fs kind v l L r m a b h size low deep full w n bs d cap
    c
      xs k rest heap) (site : ReaderSite p r l a b h size deep full 24)
    (owns : ReaderOwns H r a b h size deep full 24 m) (fit : low + 64 = deep)
    (over : low + 72 = full) (small : deep < 2 ^ 63) (room : xs.length ≤ cap)
    (env : ParseHost p lib H fs kind v out) (step : Since H [] [(r 4 - BitVec.ofNat 64 deep, low)] 0
    heap out) : RowsLoop p lib H fs kind v l L r m a b h size low deep full w n bs d cap c xs k rest
    out := by
  have ⟨_, frame, feed, pair, since, block, first, last, stop, rows, progress⟩ := s
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have upper : r 4 - 64#64 = r 4 - BitVec.ofNat 64 deep + BitVec.ofNat 64 low := by
    subst fit
    rw [BitVec.ofNat_add]
    generalize BitVec.ofNat 64 low = y
    bv_omega
  have lower : Part (r 4 - BitVec.ofNat 64 deep, low) (r 4 - BitVec.ofNat 64 deep, full) := by
    simpa using part_slice (a := r 4 - BitVec.ofNat 64 deep) (n := full) (o := 0) (k := low)
      (by omega)
  have top : Part (r 4 - 64#64, 72) (r 4 - BitVec.ofNat 64 deep, full) := by
    rw [upper]
    exact part_slice (by omega)
  have halves : Apart (r 4 - BitVec.ofNat 64 deep, low) (r 4 - 64#64, 72) := by
    have := (slice_apart (a := r 4 - BitVec.ofNat 64 deep) (o := 0) (k := low) (q := low) (j := 72)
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
    (since.inside step (by simpa [Covered] using .inr (.inr lower))), block.since step, by x_fact,
    by x_fact, by x_fact, rows.since step ?_ records, progress⟩
  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact fun y hit => .inl (owns.stack.hit (r := (_, _)) (lower y hit))

end BtcLean.Impl.ISA.X86.Parse
