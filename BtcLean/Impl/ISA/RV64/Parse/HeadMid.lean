import BtcLean.Impl.ISA.RV64.Parse.BlockFrame
import BtcLean.Impl.ISA.RV64.Parse.BlockOwns
import BtcLean.Impl.ISA.RV64.Parse.BlockSite
import BtcLean.Impl.ISA.RV64.Parse.PairAt
import BtcLean.Impl.ISA.RV64.Parse.ParseHost

/-!
  # The state of Core's block reader between two parts of the header on RV64

  Checked claims:
  * `HeadMid.next`: the facts hold with more bytes of the header.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Chain Wide

/-- The first `k` bytes of the header are in the block. -/
structure HeadMid (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (bs : List UInt8) (k : Nat)
    (heap : Memory) : Prop where
  /-- The code, the library and the constants. -/
  env : ParseHost p lib H cell kind v heap
  /-- The saved registers. -/
  frame : BlockFrame r v heap
  /-- The stream. -/
  feed : StreamAt p H a b size (bs.drop k) heap
  /-- The pair for the reader of the transactions leads to the stream. -/
  pair : PairAt p H (r 2 - 120#64) a heap
  /-- Its first part is the function's first argument. -/
  first : readLE heap (r 2 - 120#64) 8 = r 10
  /-- What has changed. -/
  since : Since H [] [(a, 32), (r 11, 80), (r 2 - 5264#64, 5264)] 0 m heap
  /-- The bytes of the header. -/
  text : Spells (r 11) (bs.take k) heap
  /-- They come from the stream. -/
  enough : k ≤ bs.length

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b : Word}
  {size k n : Nat} {bs : List UInt8} {m heap out : Memory} {r : Nat → Word}

/-- Two byte strings in a row. -/
theorem spells_append {xs ys : List UInt8} {c : Word} (one : Spells c xs m)
    (two : Spells (c + BitVec.ofNat 64 xs.length) ys m) : Spells c (xs ++ ys) m := fun i lt => by
  rw [List.length_append] at lt
  by_cases head : i < xs.length
  · rw [List.getElem_append_left head]
    exact one i head
  · have := two (i - xs.length) (by omega)
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)] at this
    rw [List.getElem_append_right (by omega)]
    exact this

/-- The next `n` bytes have arrived. -/
theorem HeadMid.next (s : HeadMid p lib H cell kind v r m a b size bs k heap)
    (site : BlockSite p r a b size) (owns : BlockOwns H r a b size m) (fit : k + n ≤ 80)
    (enough : k + n ≤ bs.length) (env : ParseHost p lib H cell kind v out)
    (step : Since H [] [(a, 32), (r 11 + BitVec.ofNat 64 k, n), (r 2 - 5264#64, 5144),
      (r 2 - 104#64, 48)] 0 heap out)
    (feed : StreamAt p H a b size ((bs.drop k).drop n) out)
    (text : Spells (r 11 + BitVec.ofNat 64 k) ((bs.drop k).take n) out) :
    HeadMid p lib H cell kind v r m a b size bs (k + n) out := by
  have ⟨_, frame, _, pair, first, since, old, _⟩ := s
  have ⟨link, stack, object, one, two, three, four, five⟩ := site
  have low := since.owned owns.stack
  have block := since.owned owns.object
  have inside : Part (r 11 + BitVec.ofNat 64 k, n) (r 11, 80) := part_slice fit
  have wide : Part (r 11, 80) (r 11, 104) := .head (by decide)
  have field : Part (r 11 + BitVec.ofNat 64 k, n) (r 11, 104) := fun x hit => wide x (inside x hit)
  have offStack := three.mono_right field
  have old' : Part (r 11, k) (r 11, 104) := .head (by omega)
  have pairOwn := taken_part low (b := r 2 - 120#64) (k := 16) (by region)
  have words := step.copy pairOwn (by simpa using ⟨by region, by region, by region, by region⟩)
  have saved := step.copy (taken_part low (b := r 2 - 56#64) (k := 56) (by region))
    (by simpa using ⟨by region, by region, by region, by region⟩)
  have before : Apart (r 11 + BitVec.ofNat 64 k, n) (r 11, k) := by
    have := object.2.1
    simpa using slice_apart (a := r 11) (o := 0) (k := k) (q := k) (j := n) (by omega)
      (by simp only at this; omega)
  have kept := step.copy (taken_part block old') (by
    simpa using ⟨(four.mono old').symm, before, (three.mono_right old').mono (by region),
      (three.mono_right old').mono (by region)⟩)
  have size : (bs.take k).length = k := by rw [List.length_take]; omega
  refine ⟨env, frame.copied saved, by rwa [List.drop_drop] at feed,
    pair.since step (by simpa using ⟨by region, by region, by region, by region⟩), ?_,
    since.inside step ?_, ?_, enough⟩
  · clear saved kept
    rv_fact
  · simpa [Covered] using ⟨.inl .refl, .inr (.inl inside), .inr (.inr (by region)),
      .inr (.inr (by region))⟩
  · rw [List.take_add]
    exact spells_append (old.moved kept (by omega)) (by rwa [size])

end BtcLean.Impl.ISA.RV64.Parse
