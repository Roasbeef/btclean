import BtcLean.Impl.ISA.RV64.Parse.Progress
import BtcLean.Impl.ISA.RV64.Parse.RowBlock
import BtcLean.Impl.ISA.X86.Parse.ParseHost
import BtcLean.Impl.ISA.X86.Parse.ReaderFrame
import BtcLean.Impl.ISA.X86.Parse.ReaderOwns

/-!
  # The loops that fill a vector on x86-64

  The readers of inputs, outputs, witness items and transactions append one
  record after the other.

  Checked claims:
  * `RowsLoop.next`: the facts hold with one more record.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since part_slice slice_apart taken_part)
open BtcLean.Impl.ISA.RV64.Parse (AllMade Far Made PairAt Progress RowBlock RowLayout StreamAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d : Word}
  {size low deep full n k w c c' cap : Nat} {bs rest rest' : List UInt8} {m heap out : Memory}
  {r : Nat → Word} {α : Type} [Codec α] {L : RowLayout α} {xs : List α} {x : α}

/-- The facts at the start of each round of a loop that reads `n` records. The
reader started in the memory `m`. The vector with its header at `h` has the
records `xs` in a block for `cap` records at `d`, and `k` records are left. The
used stack has `low` bytes below the saved registers. -/
structure RowsLoop (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (L : RowLayout α) (r : Nat → Word) (m : Memory) (a b h : Word) (size low deep full w n : Nat)
    (bs : List UInt8) (d : Word) (cap c : Nat) (xs : List α) (k : Nat) (rest : List UInt8)
    (heap : Memory) : Prop where
  /-- The code, the library and the constants. -/
  env : ParseHost p lib H fs kind v heap
  /-- The saved registers. -/
  frame : ReaderFrame r v l heap
  /-- The stream. -/
  feed : StreamAt (user p) H a b size rest heap
  /-- The argument. -/
  pair : PairAt (user p) H (r 7) a heap
  /-- What has changed. -/
  since : Since H [] [(a, 32), (h, 24), (r 4 - BitVec.ofNat 64 deep, full)] c m heap
  /-- The block. -/
  block : RowBlock H m d (L.step * cap) heap
  /-- The start of the records. -/
  first : readLE heap h 8 = d
  /-- The end of the records. -/
  last : readLE heap (h + 8#64) 8 = d + BitVec.ofNat 64 (L.step * xs.length)
  /-- The end of the block. -/
  stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (L.step * cap)
  /-- The records. -/
  rows : AllMade H L (Far H m d (L.step * cap)) d xs heap
  /-- The decoder. -/
  progress : Progress w n bs xs k rest

/-- One round. The step fills the next record and may use the stack below the
saved registers. -/
theorem RowsLoop.next (s : RowsLoop p lib H fs kind v l L r m a b h size low deep full w n bs d cap
    c
      xs (k + 1) rest heap) (site : ReaderSite p r l a b h size deep full 24)
    (owns : ReaderOwns H r a b h size deep full 24 m) (fit : low + 64 = deep)
    (over : low + 72 = full) (small : deep < 2 ^ 63) (room : xs.length < cap)
    (env : ParseHost p lib H fs kind v out) (step : Since H [] [(a, 32), (h + 8#64, 8),
    (d + BitVec.ofNat 64 (L.step * xs.length), L.step),
      (r 4 - BitVec.ofNat 64 deep, low)] c' heap out)
    (last : readLE out (h + 8#64) 8 = d + BitVec.ofNat 64 (L.step * (xs.length + 1)))
    (feed : StreamAt (user p) H a b size rest' out)
    (made : Made H L (Far H m d (L.step * cap))
      (d + BitVec.ofNat 64 (L.step * xs.length)) x out)
    (one : Codec.decode rest = some (x, rest')) (took : rest'.length + w ≤ rest.length) :
    RowsLoop p lib H fs kind v l L r m a b h size low deep full w n bs d cap (c + c') (xs ++ [x]) k
      rest' out := by
  have ⟨_, frame, _, pair, since, block, first, last', stop, rows, progress⟩ := s
  have ⟨link, stack, object, one', two', three', four', five', six', seven', eight'⟩ := site
  have fits : L.step * xs.length + L.step ≤ L.step * cap := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ room
  have inside : Part (d + BitVec.ofNat 64 (L.step * xs.length), L.step) (d, L.step * cap) :=
    part_slice fits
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
  have middle : Part (h + 8#64, 8) (h, 24) := part_slice (o := 8) (by decide)
  have own {q : Word × Nat} (q_own : H.Owned m q.1 q.2) : H.Owned heap q.1 q.2 := since.owned q_own
  have offStream := (block.apart owns.stream).mono inside
  have offStack := (block.apart owns.stack).mono inside
  have offHeader := (block.apart owns.object).mono inside
  have offPair := (block.apart owns.pair).mono inside
  have count : (xs ++ [x]).length = xs.length + 1 := by simp
  have front : Copy heap out h h 8 := step.copy (own (q := (h, 8)) (owns.object.head 8 (by decide)))
    (by simpa using ⟨by region, by region, by region, by region⟩)
  have back : Copy heap out (h + 16#64) (h + 16#64) 8 :=
    step.copy
      (own (q := (h + 16#64, 8))
      (taken_part owns.object (part_slice (o := 16) (k := 8) (by decide))))
      (by simpa using ⟨by region, by region, by region, by region⟩)
  refine ⟨env, frame.copied (step.copy (own (q := (r 4 - 64#64, 72))
      (taken_part owns.stack top)) ?_), feed, pair.since step ?_,
    (since.trans step (by simp) ?_), block.since step, by x_fact, by rw [last, count], by x_fact,
    (rows.since step ?_ ?_).push made, progress.step one took⟩
  all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, List.nil_append]
  · exact ⟨(one'.mono top).symm, (three'.mono top).symm.mono middle, offStack.mono_right top,
      halves⟩
  · exact ⟨eight', seven'.mono middle, offPair, four'.mono lower⟩
  · exact ⟨.inl (.inl .refl), .inl (.inr (.inl middle)), .inr fun y hit =>
      block.fresh y (inside y hit),
      .inl (.inr (.inr lower))⟩
  · exact ⟨fun y hit => .inl (owns.stream.hit (r := (a, 32)) hit),
      fun y hit => .inl (owns.object.hit (r := (h, 24)) (middle y hit)),
      fun y hit => .inr (inside y hit),
      fun y hit => .inl (owns.stack.hit (r := (r 4 - BitVec.ofNat 64 deep, full)) (lower y hit))⟩
  · have old : Part (d, L.step * xs.length) (d, L.step * cap) := .head (by omega)
    have gone : Apart (d + BitVec.ofNat 64 (L.step * xs.length), L.step)
        (d, L.step * xs.length) := by
      have := slice_apart (a := d) (o := 0) (k := L.step * xs.length) (q := L.step * xs.length)
        (j := L.step) (by omega) (by have := block.low; omega)
      simpa using this
    refine step.copy (taken_part block.taken old) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨((block.apart owns.stream).mono old).symm,
      ((block.apart owns.object).mono old).symm.mono middle, gone,
      ((block.apart owns.stack).mono old).symm.mono lower⟩

end BtcLean.Impl.ISA.X86.Parse
