import BtcLean.Impl.ISA.RV64.Parse.HeadMid
import BtcLean.Impl.ISA.RV64.Parse.PairAt
import BtcLean.Impl.ISA.RV64.Parse.StreamAt
import BtcLean.Impl.ISA.X86.Parse.BlockFrame
import BtcLean.Impl.ISA.X86.Parse.BlockOwns
import BtcLean.Impl.ISA.X86.Parse.BlockSite
import BtcLean.Impl.ISA.X86.Parse.ParseHost

/-!
  # The header of a block, partly read, on x86-64

  Checked claims:
  * `HeadMid.next`: the state of the reader after the next bytes of the header
    have arrived.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since Spells part_slice slice_apart taken_part)
open BtcLean.Impl.ISA.RV64.Parse (PairAt StreamAt spells_append)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

/-- The first `k` bytes of the header are in the block. -/
structure HeadMid (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (bs : List UInt8) (k : Nat)
    (heap : Memory) : Prop where
  /-- The code, the library and the constants. -/
  env : ParseHost p lib H fs kind v heap
  /-- The saved registers. -/
  frame : BlockFrame r v l heap
  /-- The stream. -/
  feed : StreamAt (user p) H a b size (bs.drop k) heap
  /-- The pair for the reader of the transactions leads to the stream. -/
  pair : PairAt (user p) H (r 4 - 72#64) a heap
  /-- Its first part is the function's first argument. -/
  first : readLE heap (r 4 - 72#64) 8 = r 7
  /-- What has changed. -/
  since : Since H [] [(a, 32), (r 6, 80), (r 4 - 5112#64, 5120)] 0 m heap
  /-- The bytes of the header. -/
  text : Spells (r 6) (bs.take k) heap
  /-- They come from the stream. -/
  enough : k ≤ bs.length

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b : Word}
  {size k n : Nat} {bs : List UInt8} {m heap out : Memory} {r : Nat → Word}

/-- The next `n` bytes have arrived. -/
theorem HeadMid.next (s : HeadMid p lib H fs kind v l r m a b size bs k heap)
    (site : BlockSite p r l a b size) (owns : BlockOwns H r a b size m) (fit : k + n ≤ 80)
    (enough : k + n ≤ bs.length) (env : ParseHost p lib H fs kind v out)
    (step : Since H [] [(a, 32), (r 6 + BitVec.ofNat 64 k, n), (r 4 - 5112#64, 5040)] 0 heap
      out)
    (feed : StreamAt (user p) H a b size ((bs.drop k).drop n) out)
    (text : Spells (r 6 + BitVec.ofNat 64 k) ((bs.drop k).take n) out) :
    HeadMid p lib H fs kind v l r m a b size bs (k + n) out := by
  have ⟨_, frame, _, pair, first, since, old, _⟩ := s
  have ⟨link, stack, object, one, two, three, four, five⟩ := site
  have low := since.owned owns.stack
  have block := since.owned owns.object
  have inside : Part (r 6 + BitVec.ofNat 64 k, n) (r 6, 80) := part_slice fit
  have wide : Part (r 6, 80) (r 6, 104) := .head (by decide)
  have field : Part (r 6 + BitVec.ofNat 64 k, n) (r 6, 104) := fun x hit => wide x (inside x hit)
  have offStack := three.mono_right field
  have old' : Part (r 6, k) (r 6, 104) := .head (by omega)
  have pairOwn := taken_part low (b := r 4 - 72#64) (k := 16) (by region)
  have words := step.copy pairOwn (by simpa using ⟨by region, by region, by region⟩)
  have saved := step.copy (taken_part low (b := r 4 - 32#64) (k := 40) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have before : Apart (r 6 + BitVec.ofNat 64 k, n) (r 6, k) := by
    have := object.2.1
    simpa using slice_apart (a := r 6) (o := 0) (k := k) (q := k) (j := n) (by omega)
      (by simp only at this; omega)
  have kept := step.copy (taken_part block old') (by
    simpa using ⟨(four.mono old').symm, before, (three.mono_right old').mono (by region)⟩)
  have size : (bs.take k).length = k := by rw [List.length_take]; omega
  refine ⟨env, frame.copied saved, by rwa [List.drop_drop] at feed,
    pair.since step (by simpa using ⟨by region, by region, by region⟩), ?_,
    since.inside step ?_, ?_, enough⟩
  · clear saved kept
    x_fact
  · simpa [Covered] using ⟨.inl .refl, .inr (.inl inside), .inr (.inr (by region))⟩
  · rw [List.take_add]
    exact spells_append (old.moved kept (by omega)) (by rwa [size])

end BtcLean.Impl.ISA.X86.Parse
