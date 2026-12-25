import BtcLean.Impl.ISA.RV64.CoreEvalGrowStack
import BtcLean.Impl.ISA.RV64.CoreEvalTemp

/-!
  # A byte vector that the growing insertion copies on RV64

  The insertion reads a vector and changes the header and the outer block
  of the script stack and the part of the machine stack below the body.

  Checked claims:
  * A vector in the frame whose block belongs to EvalScript can be copied.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out array a t item back o : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k j n c room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u v : State} {post : State → Prop}

/-- The slots that the growing insertion may change. -/
def growSlots : List (Word × Nat) := [(18446744073709547408#64, 4208)]

/-- They lie below the body. -/
theorem growSlots_spots : spots E.sp growSlots = [growRange (E.sp - 112#64)] := by
  simp only [growSlots, spots, List.map_cons, List.map_nil, growRange, BitVec.sub_eq_add_neg,
    BitVec.add_assoc]
  rfl

/-- The vector at `item` can be copied to a full stack. -/
structure Item (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (E : EvalCall) (m : Memory)
    (out : Word) (cap : Nat) (item ptr : Word) (c : Nat) (bytes : List UInt8) : Prop where
  /-- The vector to be copied. -/
  source : ByteVector m item ptr c bytes
  /-- The header of the vector can be read. -/
  header : Span p.readable item 24
  /-- It is aligned. -/
  itemEven : item.toNat % 8 = 0
  /-- So can its contents. -/
  contents : Span p.readable ptr bytes.length
  /-- The header is in use. -/
  headerOwned : H.Owned m item 24
  /-- The contents are not on the shared stack. -/
  contentsAway : Apart S (ptr, bytes.length)
  /-- The contents are in use as well. -/
  contentsOwned : H.Owned m ptr bytes.length
  /-- The insertion does not change the header. -/
  headerClear : ∀ r ∈ growRanges (E.sp - 112#64) E.vec out cap, Apart r (item, 24)
  /-- Neither does it change the contents. -/
  contentsClear : ∀ r ∈ growRanges (E.sp - 112#64) E.vec out cap, Apart r (ptr, bytes.length)

/-- The insertion does not change a slot of the body. -/
private theorem slot_clear (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (slot : (o + 65776#64).toNat + 24 ≤ 67520) (gap : ∀ z ∈ growSlots, SlotsApart z (o, 24)) :
    ∀ r ∈ growRanges (E.sp - 112#64) E.vec out cap, Apart r (E.sp + o, 24) := by
  have part := E.slot o 24 slot
  rw [growRanges, ← List.singleton_append, ← growSlots_spots]
  intro r mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨z, own, rfl⟩ := List.mem_map.mp mem
    exact (gap z own).spots
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (fixed.apart.mono part).symm
  · exact (h.work.away r (List.mem_append_left _ (by simp [stageBlocks, stackBlocks, mem]))
      ).mono_right (part.trans fixed.frame.inside)

/-- It does not change a payload or a temporary block. -/
private theorem block_clear {b : Word × Nat} (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (own : b ∈ scriptBlocks old room ++ temp) :
    ∀ r ∈ growRanges (E.sp - 112#64) E.vec out cap, Apart r b := by
  have low := E.slots (os := growSlots) (by decide)
  have mine' : b ∈ stageBlocks old room out cap rows temp := by
    rcases List.mem_append.mp own with own | own <;> simp [stageBlocks, own]
  have pairs := (List.pairwise_append.mp h.work.apart).1
  rw [stageBlocks, stackBlocks] at pairs
  obtain ⟨-, right, first⟩ := List.pairwise_append.mp pairs
  have second := (List.pairwise_append.mp right).2.2
  rw [growRanges, ← List.singleton_append, ← growSlots_spots]
  intro r mem
  rcases List.mem_append.mp mem with mem | mem
  · exact (h.away ((low r mem).trans fixed.frame.inside)).2 b mine'
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (h.away fixed.inside).2 b mine'
  · rcases List.mem_append.mp own with own | own
    · exact (first b own r (by simp [mem])).symm
    · exact second r (by simp [mem]) b own

/-- A vector in the frame with a block of EvalScript can be copied. -/
theorem Stage.slotItem (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (v : ByteVector m (E.sp + o) t c bytes) (slot : (o + 65776#64).toNat + 24 ≤ 67520)
    (even : o.toNat % 8 = 0) (gap : ∀ z ∈ growSlots, SlotsApart z (o, 24))
    (own : ∀ b ∈ scriptBlocks t c, b ∈ scriptBlocks old room ++ temp) :
    Item p H S E m out cap (E.sp + o) t c bytes := by
  have inS := fixed.frame.slot o 24 slot
  have head : Span p.readable (E.sp + o) 24 := span_part fixed.ses.read inS ⟨_, fixed.ses.last⟩
  have owned := h.work.owned (r := (E.sp + o, 24)) ⟨S, List.mem_cons_self, inS⟩
  have clear := slot_clear fixed h slot gap
  have evenItem : (E.sp + o).toNat % 8 = 0 := by
    have := fixed.frame.aligned
    rw [BitVec.toNat_add]
    omega
  by_cases none : bytes = []
  · have null (q : Word × Nat) : Apart q (t, bytes.length) := by
      intro x _ hit
      rw [none] at hit
      exact absurd hit (Nat.not_lt_zero _)
    have := t.isLt
    exact ⟨v, head, evenItem, ⟨by rw [none, List.length_nil]; omega,
      fun i lt => by simp [none] at lt⟩, owned,
      null S, fun i lt => by simp [none] at lt, clear, fun r _ => null r⟩
  · obtain ⟨b, mem, part⟩ := v.inside none
    have mine' : b ∈ stageBlocks old room out cap rows temp ++ mine := by
      rcases List.mem_append.mp (own b mem) with own | own <;> simp [stageBlocks, own]
    have := v.fits
    have := v.small
    exact ⟨v, head, evenItem, fixed.ses.readable h.work (r := (t, bytes.length))
        ⟨b, List.mem_cons_of_mem _ mine', part⟩, owned,
      ((h.work.away b mine').mono part).symm,
      h.work.owned (r := (t, bytes.length)) ⟨b, List.mem_cons_of_mem _ mine', part⟩, clear,
      fun r mem' => (block_clear fixed h (own b mem) r mem').mono_right part⟩

end BtcLean.Impl.ISA.RV64.CoreEval
