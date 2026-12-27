import BtcLean.Impl.ISA.RV64.Parse.GrowBytes
import BtcLean.Impl.ISA.RV64.Parse.ItemStart

/-!
  # Room for the bytes of a witness item in Core on RV64

  Checked claims:
  * `itemGrow`: an item without bytes is finished, and any other item gets a
    block for the first 5,000,000 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h e : Word}
  {size : Nat} {rest tail : List UInt8} {heap m : Memory} {r u : Nat → Word} {x : UInt64}

/-- The item has a block of `k` bytes at `d`. All `x` bytes fit, or `x` is
larger than the largest read. -/
structure ItemOpen (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (a b h e d : Word) (size k : Nat) (x : UInt64) (tail : List UInt8)
    (heap : Memory) (u : Nat → Word) (m : Memory) : Prop where
  /-- The facts of the round. -/
  mid : ItemMid p lib H cell kind v r a b h e size heap (units k) tail u m
  /-- The size is not zero. -/
  some : 0 < k
  /-- The largest read. -/
  small : k ≤ 5000000
  /-- All bytes or the largest read. -/
  part : k = x.toNat ∨ k = 5000000 ∧ k < x.toNat
  /-- The header of the item. -/
  item : ItemBlock H heap e d k m
  /-- The start of the block. -/
  u13 : u 13 = d
  /-- The bytes that are left. -/
  u8 : u 8 = BitVec.ofNat 64 k
  /-- The bytes after this read. -/
  u9 : u 9 = BitVec.ofNat 64 k
  /-- The bytes so far. -/
  u18 : u 18 = 0#64
  /-- The size. -/
  u20 : u 20 = BitVec.ofNat 64 x.toNat

/-- The item is finished, or it has a block. -/
def ItemGrown (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (a b h e : Word) (size : Nat) (x : UInt64) (rest tail : List UInt8)
    (heap : Memory) (t : State) : Prop :=
  ItemDone p lib H cell kind v r a b h e size rest heap t ∨
  ∃ d k, t.pc = coreRV64ReadTxBase + 1002#64 ∧
    ItemOpen p lib H cell kind v r a b h e d size k x tail heap t.regs t.mem

set_option maxRecDepth 65536 in
/-- The item gets a block of `k` bytes. -/
theorem itemBlock {k : Nat} (site : ReaderSite p r a b h size 4992 24)
    (spot : RowSpot H r a b h size 4992 24 e heap)
    (stackTaken : H.Owned heap (r 2 - 4992#64) 4992) (headerTaken : H.Owned heap h 24)
    (left : Room H heap scriptRoom) (some : 0 < k) (small : k ≤ 5000000)
    (part : k = x.toNat ∨ k = 5000000 ∧ k < x.toNat)
    (s : ItemMid p lib H cell kind v r a b h e size heap 0 tail u m) (blank : ItemBlank e m)
    (u8 : u 8 = BitVec.ofNat 64 k) (u9 : u 9 = 0#64) (u15 : u 15 = BitVec.ofNat 64 k)
    (u20 : u 20 = BitVec.ofNat 64 x.toNat) (u21 : u 21 = e) :
    Leads p lib ⟨coreRV64ReadTxBase + 956#64, u, m⟩
      (ItemGrown p lib H cell kind v r a b h e size x rest tail heap) := by
  have ⟨env, regs, u19, feed, pair, step, last⟩ := s
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u22, u23, u24, u25, u26, kept⟩ := regs
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have ⟨first, last', stop⟩ := blank
  have code' := code .readTx
  rv_run code'
  rw [short_word (by omega), up_down (by omega), toNat_small (by omega)]
  refine leads_branch (fun _ => ?_) fun no => absurd some no
  rv_run code'
  have object' : Owned p.readable p.writable 8 (e, 24) := rowOwned
  have low := step.owned stackTaken
  rv_heap (leads_growBytes (o := e) (n := k) (v := v) (kind := kind) env
    (small := by unfold largeLimit; omega) (stackTaken := taken_part low (by rv_side))
    (taken := step.owned rowTaken)
    (room := (left.still step).less (by unfold scriptRoom units; omega)))
    with q m2 same keeps ⟨since, d, item⟩
  have ⟨start, _, _, block⟩ := item
  have feed2 := feed.since since (by simpa using ⟨by region, by region⟩)
    (by simpa using ⟨by region, by region⟩)
  have code' := env.code .readTx
  rv_run code' 1002
  refine .done (.inr ⟨d, k, rfl, ⟨((ItemMid.next s site spot headerTaken since ?_ env feed2 ?_
    ?_).cast (Nat.zero_add _)), some, small, part, { item with block := { block with
      fresh := block.fresh.since step } }, ?_, ?_, ?_, ?_, ?_⟩⟩)
  · simpa [Covered] using ⟨.inr (.inl .refl), .inr (.inr (by region))⟩
  · exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by dsimp only; rv_keeps⟩
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The code between the size and the first read. -/
theorem itemGrow (site : ReaderSite p r a b h size 4992 24)
    (spot : RowSpot H r a b h size 4992 24 e heap)
    (stackTaken : H.Owned heap (r 2 - 4992#64) 4992) (headerTaken : H.Owned heap h 24)
    (left : Room H heap scriptRoom) (found : readSize rest = some (x, tail))
    (limit : x.toNat ≤ sizeLimit)
    (s : ItemMid p lib H cell kind v r a b h e size heap 0 tail u m) (blank : ItemBlank e m)
    (u10 : u 10 = x.toBitVec) (u21 : u 21 = e) :
    Leads p lib ⟨coreRV64ReadTxBase + 932#64, u, m⟩
      (ItemGrown p lib H cell kind v r a b h e size x rest tail heap) := by
  have ⟨env, regs, u19, feed, pair, step, last⟩ := s
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u22, u23, u24, u25, u26, kept⟩ := regs
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have ⟨first, last', stop⟩ := blank
  unfold sizeLimit at limit
  replace u10 : u 10 = BitVec.ofNat 64 x.toNat := by
    rw [u10]
    exact BitVec.eq_of_toNat_eq (by simp)
  have code' := code .readTx
  rv_run code'
  rw [short_word (by omega)]
  refine leads_branch (fun none => ?_) fun some => ?_
  · have zero : x.toNat = 0 := ofNat_zero (by omega) none
    have empty : readBytes rest = some ([], tail) := by
      rw [readBytes, found, Option.bind_some, zero]
      simp [takeBytes]
    obtain ⟨y, none, decoded⟩ := bytes_some empty
    have took := bytes_takes empty
    refine .done (.inl (.inl ⟨y, tail, decoded, took, rfl, ⟨env, ⟨by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩, by rv_fact, feed,
      pair, step.less (by omega), last⟩, made_blank none first last'⟩))
  have pos : 0 < x.toNat := Nat.pos_of_ne_zero fun zero => some (by rw [zero])
  rv_run code'
  rw [short_word (by omega), toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun many => ?_
  · refine itemBlock (k := x.toNat) site spot stackTaken headerTaken left pos few (.inl rfl)
      ⟨env, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_keeps⟩, by rv_fact, feed, pair, step, last⟩ blank ?_ ?_ ?_ ?_ ?_ <;> rv_fact
  · rv_run code' 956
    refine itemBlock (k := 5000000) site spot stackTaken headerTaken left (by decide) le_rfl
      (.inr ⟨rfl, by omega⟩)
      ⟨env, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_keeps⟩, by rv_fact, feed, pair, step, last⟩ blank ?_ ?_ ?_ ?_ ?_ <;> rv_fact

end BtcLean.Impl.ISA.RV64.Parse
