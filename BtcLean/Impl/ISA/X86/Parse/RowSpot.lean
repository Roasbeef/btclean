import BtcLean.Impl.ISA.X86.Parse.RowsLoop

/-!
  # The place of the next record on x86-64

  Checked claims:
  * `RowsLoop.spot`: the block has a place for the next record, apart from
    everything that the caller uses.
  * `RowsLoop.more`: the block does not end there.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (part_slice taken_part)
open BtcLean.Impl.ISA.RV64.Parse (Far RowLayout owned_row)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

/-- The place of `step` bytes at `e` for a new record of the vector with its
header at `h`. -/
structure RowSpot {p : Permissions} (H : Heap (UserData p)) (r : Nat → Word) (a b h : Word)
    (size deep full step : Nat) (e : Word) (heap : Memory) : Prop where
  /-- The program may use the place. -/
  owned : Owned (reads p) (writes p) 8 (e, step)
  /-- It is in use. -/
  taken : H.Owned heap e step
  /-- The stream is elsewhere. -/
  stream : Apart (e, step) (a, 32)
  /-- Its bytes are elsewhere. -/
  bytes : Apart (e, step) (b, size)
  /-- The stack is elsewhere. -/
  stack : Apart (e, step) (r 4 - BitVec.ofNat 64 deep, full)
  /-- The header is elsewhere. -/
  header : Apart (e, step) (h, 24)
  /-- The argument is elsewhere. -/
  pair : Apart (e, step) (r 7, 16)

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d : Word}
  {size low deep full n k w c cap : Nat} {bs rest : List UInt8} {m heap : Memory}
  {r : Nat → Word} {α : Type} [Codec α] {L : RowLayout α} {xs : List α}

/-- The next record has a place. -/
theorem RowsLoop.spot (s : RowsLoop p lib H fs kind v l L r m a b h size low deep full w n bs d cap
    c
      xs k rest heap) (owns : ReaderOwns H r a b h size deep full 24 m) (room : xs.length < cap)
    (eight : L.step % 8 = 0) :
    RowSpot H r a b h size deep full L.step (d + BitVec.ofNat 64 (L.step * xs.length)) heap := by
  have inside : Part (d + BitVec.ofNat 64 (L.step * xs.length), L.step) (d, L.step * cap) :=
    part_slice (by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ room)
  exact ⟨owned_row s.block.owned room eight, taken_part s.block.taken inside,
    (s.block.apart owns.stream).mono inside, (s.block.apart owns.bytes).mono inside,
    (s.block.apart owns.stack).mono inside, (s.block.apart owns.object).mono inside,
    (s.block.apart owns.pair).mono inside⟩

/-- What a new record must avoid is in use. -/
theorem RowsLoop.far (s : RowsLoop p lib H fs kind v l L r m a b h size low deep full w n bs d cap c
      xs k rest heap) {y : Word} (far : Far H m d (L.step * cap) y) : H.taken heap y :=
  far.elim (fun own => s.since.used y own (by simp [Outside])) fun hit =>
    s.block.taken.hit (r := (d, L.step * cap)) hit

/-- The block ends behind the next record. -/
theorem RowsLoop.more (s : RowsLoop p lib H fs kind v l L r m a b h size low deep full w n bs d cap
    c
      xs k rest heap) (room : xs.length < cap) (pos : 0 < L.step) :
    d + BitVec.ofNat 64 (L.step * cap) ≠ d + BitVec.ofNat 64 (L.step * xs.length) := by
  intro eq
  have low := s.block.low
  have less : L.step * xs.length < L.step * cap := Nat.mul_lt_mul_of_pos_left room pos
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj d).mp eq)
  rw [toNat_small (by omega), toNat_small (by omega)] at eq
  omega

end BtcLean.Impl.ISA.X86.Parse
