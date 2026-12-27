import BtcLean.Impl.ISA.X86.Parse.GrowBytes
import BtcLean.Impl.ISA.X86.Parse.ItemClose
import BtcLean.Impl.ISA.X86.Parse.ItemMid

/-!
  # The block for one witness item in Core on x86-64

  Checked claims:
  * `itemGrow`: an empty item is finished. Any other size gets a block for the
    first read.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part)
open BtcLean.Impl.ISA.RV64.Parse (PairAt StreamAt ItemBlank ItemBlock itemLayout Made made_blank
  Room scriptRoom streamLimit readSize sizeLimit
  readBytes takeBytes bytes_some bytes_takes)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h e d : Word}
  {size goal n len : Nat} {rest tail : List UInt8} {heap m : Memory} {r u : Nat → Word} {g : Flags}
  {x : UInt64}

/-- The item has a block of `k` bytes at `d`. All `x` bytes fit, or `x` is
larger than the largest read. -/
structure ItemOpen (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v : Word)
    (r : Nat → Word) (a b h e d : Word) (size goal n k : Nat) (x : UInt64) (tail : List UInt8)
    (heap : Memory) (u : Nat → Word) (m : Memory) : Prop where
  /-- The facts of the round. -/
  mid : ItemMid p lib H fs kind v r a b h e e size goal n heap (units k) tail u m
  /-- The size is not zero. -/
  some : 0 < k
  /-- The largest read. -/
  small : k ≤ 5000000
  /-- All bytes or the largest read. -/
  part : k = x.toNat ∨ k = 5000000 ∧ k < x.toNat
  /-- The header of the item. -/
  item : ItemBlock H heap e d k m
  /-- The bytes that are read. -/
  u3 : u 3 = BitVec.ofNat 64 k
  /-- The bytes so far after this read. -/
  u5 : u 5 = BitVec.ofNat 64 k
  /-- The bytes so far before this read. -/
  u12 : u 12 = 0#64
  /-- The size. -/
  u14 : u 14 = x.toBitVec

/-- The item is finished, or it has a block. -/
def ItemGrown (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v : Word)
    (r : Nat → Word) (a b h e : Word) (size goal n : Nat) (x : UInt64) (rest tail : List UInt8)
    (len : Nat) (heap : Memory) (t : State) : Prop :=
  ItemDone p lib H fs kind v r a b h e size goal n len rest heap t ∨
  ∃ d k, t.pc = coreAMD64ReadTxBase + 1621#64 ∧ t.fsBase = fs ∧
    ItemOpen p lib H fs kind v r a b h e d size goal n k x tail heap t.regs t.mem

set_option maxRecDepth 65536 in
/-- The code between the size and the first read. -/
theorem itemGrow (site : ReaderSite p r l a b h size 4824 4832 24)
    (spot : RowSpot H r a b h size 4824 4832 24 e heap)
    (stackTaken : H.Owned heap (r 4 - 4824#64) 4832) (headerTaken : H.Owned heap h 24)
    (left : Room H heap scriptRoom) (found : readSize rest = some (x, tail))
    (limit : x.toNat ≤ sizeLimit) (start : d + BitVec.ofNat 64 (24 * len) = e)
    (small24 : 24 * (len + 1) < 2 ^ 63) (word : goal < 2 ^ 64) (begin_ : readLE heap h 8 = d)
    (s : ItemMid p lib H fs kind v r a b h e e size goal n heap 0 tail u m) (blank : ItemBlank e m)
    (u0 : u 0 = x.toBitVec) :
    Leads p lib ⟨coreAMD64ReadTxBase + 1386#64, u, g, m, fs⟩
      (ItemGrown p lib H fs kind v r a b h e size goal n x rest tail len heap) := by
  have ⟨env, u4, u13, df, slots, feed, pair, step, last⟩ := s
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have ⟨pairSlot, itemSlot, inputSlot, goalSlot, countSlot⟩ := slots
  have ⟨first, last', stop⟩ := blank
  have ⟨_, _, targetOld⟩ := pair
  have short : x.toNat < 2 ^ 32 := by unfold sizeLimit at limit; omega
  have begun : readLE m h 8 = d := by
    have front := step.copy (taken_part headerTaken (show Part (h, 8) _ by region))
      (by simpa using ⟨five.symm.mono_right (show Part (h, 8) (h, 24) by region),
        show Apart (h + 8#64, 8) (h, 8) by region,
        offHeader.mono_right (show Part (h, 8) (h, 24) by region),
        (three.mono (show Part (r 4 - 4824#64, 4568) (r 4 - 4824#64, 4832) by region)).mono_right
          (show Part (h, 8) (h, 24) by region)⟩)
    x_fact
  have code' := code .readTx
  x_run code'
  have wide : BitVec.setWidth 64 (BitVec.setWidth 32 x.toBitVec) = x.toBitVec :=
    BitVec.eq_of_toNat_eq (by simp; omega)
  have low : (BitVec.setWidth 32 x.toBitVec).toNat = x.toNat := by simp; omega
  rw [wide]
  refine leads_branch (fun none => ?_) fun nonzero => ?_
  · have zero : x.toNat = 0 := by rw [← low, none]; rfl
    have empty : readBytes rest = some ([], tail) := by
      rw [readBytes, found, Option.bind_some, zero]
      simp [takeBytes]
    obtain ⟨y, none', decoded⟩ := bytes_some empty
    have took := bytes_takes empty
    x_run code'
    rw [show r 4 + 18446744073709551320#64 = r 4 - 296#64 by x_fact] at env ⊢
    refine Leads.mono ?_ (fun _ done => Or.inl done)
    exact itemClosed (m := m) (x := y) site spot headerTaken stackTaken start small24 word
      decoded took slots feed pair ((step.parts (by simp [Part.refl])).less (Nat.zero_le _)) last
      (made_blank none' first last')
      (by x_fact) (by x_fact) (by x_fact) env
  have pos : 0 < x.toNat := Nat.pos_of_ne_zero fun zero => nonzero (by
    apply BitVec.eq_of_toNat_eq
    rw [low, zero]
    rfl)
  x_run code'
  obtain ⟨k, clamp, count, some, small, part⟩ : ∃ k, BitVec.setWidth 64 (if 5000000 <
      (BitVec.setWidth 32 x.toBitVec).toNat then 5000000#32
      else BitVec.setWidth 32 x.toBitVec) = BitVec.ofNat 64 k ∧
      (if 5000000 < (BitVec.setWidth 32 x.toBitVec).toNat then 5000000#32
        else BitVec.setWidth 32 x.toBitVec).toNat = k ∧ 0 < k ∧ k ≤ 5000000 ∧
      (k = x.toNat ∨ k = 5000000 ∧ k < x.toNat) := by
    rw [low]
    split_ifs with big
    · exact ⟨5000000, rfl, rfl, by decide, le_refl _, .inr ⟨rfl, big⟩⟩
    · exact ⟨x.toNat, by rw [wide]; exact BitVec.eq_of_toNat_eq (by simp), low, pos, by omega,
        .inl rfl⟩
  rw [clamp, count]
  refine leads_branch (fun _ => ?_) fun no => absurd some no
  x_run code'
  have stack1 := step.owned stackTaken
  refine leads_since (H := H) (S := [(r 4 - 4824#64, 4512)])
    (by simpa using taken_part stack1 (by region)) (by region) fun now => ?_
  have low' := now.owned stack1
  have ⟨_, _, keep, _, _⟩ := env.host
  x_heap (leads_growBytes (o := e) (n := k) (v := v) (kind := kind) env
    (small := by unfold largeLimit; omega) (stackTaken := taken_part low' (by x_side))
    (taken := now.owned (step.owned rowTaken))
    (room := ((left.still step).still now).less (by unfold scriptRoom units; omega)))
    with q m2 same keeps ⟨since, d', item⟩
  have total : Since H [] [(e, 24), (r 4 - 4824#64, 4512)] (units k) m m2 :=
    ((now.parts (T := [(e, 24), (r 4 - 4824#64, 4512)]) (by simp [Part.refl])).inside since
      (by simpa [Covered] using ⟨.inl .refl, .inr (by region)⟩)).less (by omega)
  have feed2 := feed.since total (by simpa using ⟨by region, by region⟩)
    (by simpa using ⟨by region, by region⟩)
  have slots2 : ItemSlots r h e goal n m2 := slots.copied
    (total.copy (taken_part (step.owned stackTaken) (show Part (r 4 - 304#64, 48) _ by region))
      (by simpa using ⟨by region, by region⟩))
  have mid := (s.next (w := q) site spot headerTaken total
    (by simpa [Covered] using ⟨.inr (.inl .refl), .inr (.inr (by region))⟩) env feed2
    (by x_fact) (by x_fact) (by x_fact) slots2).cast (Nat.zero_add _)
  refine .done (.inr ⟨d', k, rfl, rfl, ⟨mid, some, small, part,
    { item with block := { item.block with fresh := (item.block.fresh.since now).since step } },
    by x_fact, by x_fact, by x_fact, by x_fact⟩⟩)

end BtcLean.Impl.ISA.X86.Parse
