import BtcLean.Impl.ISA.RV64.Parse.ItemLayout
import BtcLean.Impl.ISA.X86.Parse.ItemRound
import BtcLean.Impl.ISA.X86.Parse.RowSpot

/-!
  # A batch of Core's witness loop on x86-64

  Checked claims:
  * `itemBatch`: the loop reads the rest of the batch, or throws if the decoder
    refuses an item.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part copy_trans)
open BtcLean.Impl.ISA.RV64.Parse (Room scriptRoom itemLayout)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d : Word}
  {size n goal most all k c cap : Nat} {bs rest : List UInt8} {xs : List (CountedList UInt8)}
  {m heap : Memory} {r u : Nat → Word} {g : Flags}

/-- The facts at the start of each round. An item takes at least one byte. -/
structure ItemsAt (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8) (d : Word)
    (cap c : Nat) (xs : List (CountedList UInt8)) (k : Nat) (rest : List UInt8)
    (heap : Memory) : Prop where
  /-- The vector. -/
  rows : RowsLoop p lib H fs kind v l itemLayout r m a b h size 4760 4824 4832 1 n bs d cap c xs
    k rest heap
  /-- The locals that the loop uses. -/
  slots : ItemSlots r h (d + BitVec.ofNat 64 (24 * xs.length)) goal n heap
  /-- The locals of the caller. -/
  same : Copy m heap (r 4 - 256#64) (r 4 - 256#64) 192

/-- The batch is complete, or the decoder has refused an item. The requests so
far and the bytes that are left are `most` together. -/
def ItemBatch (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal most : Nat) (bs : List UInt8)
    (d : Word) (cap : Nat) (t : State) : Prop :=
  (∃ xs k rest c, ItemsAt p lib H fs kind v l r m a b h size n goal bs d cap c xs k rest t.mem ∧
    xs.length = goal ∧ c + rest.length ≤ most ∧ t.pc = coreAMD64ReadTxBase + 1968#64 ∧
    t.fsBase = fs ∧ t.regs 4 = r 4 - 312#64 ∧ Forward t.regs) ∨
  (decodeElems (α := CountedList UInt8) n bs = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The loop reads the rest of the batch. -/
theorem itemBatch (site : ReaderSite p r l a b h size 4824 4832 24)
    (owns : ReaderOwns H r a b h size 4824 4832 24 m) (whole : Room H m all)
    (enough : most + scriptRoom ≤ all) (fits : goal ≤ cap) (few : goal ≤ n)
    (s : ItemsAt p lib H fs kind v l r m a b h size n goal bs d cap c xs k rest heap)
    (paid : c + rest.length ≤ most) (more : xs.length < goal) (u4 : u 4 = r 4 - 312#64)
    (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 1328#64, u, g, heap, fs⟩
      (ItemBatch p lib H fs kind v l r m a b h size n goal most bs d cap) := by
  obtain ⟨gap, dist⟩ : ∃ gap, goal = xs.length + 1 + gap := ⟨goal - xs.length - 1, by omega⟩
  induction gap using Nat.strong_induction_on generalizing xs k rest c u g heap with | _ gap ih =>
  ?_
  obtain ⟨s, slots, same⟩ := s
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := s.progress.count; omega⟩
  have low : d.toNat + 24 * cap < 2 ^ 63 := s.block.low
  have spot : RowSpot H r a b h size 4824 4832 24 (d + BitVec.ofNat 64 (24 * xs.length)) heap :=
    s.spot owns (by omega) (by decide)
  have word : goal < 2 ^ 64 := by omega
  have small : 24 * (xs.length + 1) < 2 ^ 63 := by omega
  refine (itemRound s.env site spot (s.since.owned owns.stack) (s.since.owned owns.object) s.feed
    s.pair s.stop (s.more (by omega) (by decide)) (whole.after s.since (by omega)) slots rfl small
    word s.first u4 df).bind fun t done => ?_
  obtain ⟨pc, q, g', out, fs'⟩ := t
  rcases done with ⟨x, rest', one, took, at_, tls, mid, made⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨s.progress.stuck none, thrown⟩)
  dsimp only at at_ tls mid made
  subst at_ tls
  have ⟨link, stack, object, one', two, three, four, five, six, seven, eight⟩ := site
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have saved := mid.step.copy (taken_part (s.since.owned owns.stack) (b := r 4 - 256#64) (k := 192)
    (by region)) (by simpa using ⟨by region, by region, by region, by region⟩)
  have s' := s.next (out := out) site owns rfl rfl (by decide) (by omega) mid.env
    (mid.step.parts (by simpa using ⟨.inl .refl, .inr (.inl .refl), .inr (.inr (.inl .refl)),
      .inr (.inr (.inr (by region)))⟩)) (by
    rw [mid.last, BitVec.add_assoc]
    exact congrArg (d + ·) (BitVec.ofNat_add (24 * xs.length) 24).symm) mid.feed
    (made.away fun y => s.far) one took
  have count' : (xs ++ [x]).length = xs.length + 1 := by simp
  have place : d + BitVec.ofNat 64 (24 * xs.length) + 24#64 =
      d + BitVec.ofNat 64 (24 * (xs ++ [x]).length) := by
    rw [count', BitVec.add_assoc]
    exact congrArg (d + ·) (BitVec.ofNat_add (24 * xs.length) 24).symm
  have slots' := place ▸ mid.slots
  have same' : Copy m out (r 4 - 256#64) (r 4 - 256#64) 192 := copy_trans saved same
  by_cases full : goal ≤ xs.length + 1
  · rw [ite_eq_left full]
    exact .done (.inl ⟨_, _, _, _, ⟨s', slots', same'⟩, by omega, by omega, rfl, rfl, mid.u4,
      mid.df⟩)
  · rw [ite_eq_right full]
    exact ih (gap - 1) (by omega) ⟨s', slots', same'⟩ (by omega) (by omega) mid.u4 mid.df
      (by omega)

end BtcLean.Impl.ISA.X86.Parse
