import BtcLean.Impl.ISA.RV64.Parse.ItemGrow
import BtcLean.Impl.ISA.RV64.Parse.TxFail

/-!
  # The bytes of a witness item in Core on RV64

  Checked claims:
  * `itemData`: the code copies the bytes of the item from the stream to its
    block, or throws if the stream has too few bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h e d : Word}
  {size k : Nat} {rest tail : List UInt8} {heap m : Memory} {r u : Nat → Word} {x : UInt64}

set_option maxRecDepth 65536 in
/-- The read of the bytes. -/
theorem itemData (site : ReaderSite p r a b h size 4992 24)
    (spot : RowSpot H r a b h size 4992 24 e heap)
    (stackTaken : H.Owned heap (r 2 - 4992#64) 4992) (headerTaken : H.Owned heap h 24)
    (feed0 : StreamAt p H a b size rest heap) (pair0 : PairAt p H (r 10) a heap)
    (left : Room H heap scriptRoom) (found : readSize rest = some (x, tail))
    (limit : x.toNat ≤ sizeLimit) (short : rest.length ≤ sizeLimit)
    (s : ItemOpen p lib H cell kind v r a b h e d size k x tail heap u m) :
    Leads p lib ⟨coreRV64ReadTxBase + 1002#64, u, m⟩
      (ItemDone p lib H cell kind v r a b h e size rest heap) := by
  have ⟨mid, positive, small, part, ⟨start, stop, _, block⟩, u13, u8, u9, u18, u20⟩ := s
  have ⟨env, regs, u19, feed, pair, step, last⟩ := mid
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u22, u23, u24, u25, u26, kept⟩ := regs
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have ⟨⟨_, data, off, few⟩, objectTaken, dataTaken, pos, fit, sfirst, slast, next,
    spells⟩ := feed
  have ⟨pairShown, pairTaken, target⟩ := pair
  unfold streamLimit at few
  unfold sizeLimit at limit
  have code' := code .readTx
  rv_run code'
  rw [up_down (by omega), word_add]
  refine leads_branch (fun no => ?_) fun _ => ?_
  · rw [toNat_small (by omega), toNat_small (by omega)] at no
    omega
  rv_run code'
  rw [add_sub_cancel_word]
  refine leads_branch (fun no => ?_) fun yes => ?_
  · rw [toNat_small (by omega), toNat_small (by omega)] at no
    have none : readBytes rest = none := by
      rw [readBytes, found]
      exact ite_eq_right (by dsimp only; omega)
    have stack1 := step.owned stackTaken
    have room : Room H m (failRoom + 1) := left.after step (by unfold scriptRoom units; omega)
    exact (txShort env stack stack1 room (by rv_fact)).mono fun t thrown =>
      .inr ⟨bytes_none short none, thrown⟩
  rw [toNat_small (by omega), toNat_small (by omega)] at yes
  have enough : k ≤ tail.length := by omega
  obtain rfl : k = x.toNat := by omega
  have good : readBytes rest = some (tail.take x.toNat, tail.drop x.toNat) := by
    rw [readBytes, found]
    exact ite_eq_left enough
  obtain ⟨y, value, decoded⟩ := bytes_some good
  have owned := block.owned
  have high := block.low
  have blockStack := (block.apart stackTaken).symm
  have blockRow := block.apart rowTaken
  have blockHeader := block.apart headerTaken
  have blockStream := block.apart feed0.objectTaken
  have blockBytes := block.apart feed0.dataTaken
  have blockPair := block.apart pair0.taken
  have src : Shown p.readable 1 (b + BitVec.ofNat 64 pos, x.toNat) :=
    shown_slice data (by omega)
  have offStack : Apart (r 2 - 4992#64, 4992) (b + BitVec.ofNat 64 pos, x.toNat) :=
    two.mono_right (part_slice (by omega))
  have offBlock : Apart (d, x.toNat) (b + BitVec.ofNat 64 pos, x.toNat) :=
    blockBytes.mono_right (part_slice (by omega))
  rv_run code'
  rw [BitVec.zero_ushiftRight, BitVec.zero_add]
  rv_call (leads_copy (n := x.toNat) bytes (small := by omega)) with q m2 changes ⟨_, copied⟩
  have all : Changes [(a, 32), (d, x.toNat), (r 2 - 4992#64, 4624)] m m2 := by region
  have arrived : Copy m m2 d (b + BitVec.ofNat 64 pos) x.toNat := copied
  have own : ∀ q ∈ [(a, 32), (d, x.toNat), (r 2 - 4992#64, 4624)], H.Owned m q.1 q.2 := by
    simpa using ⟨objectTaken, block.taken, taken_part (step.owned stackTaken) (by region)⟩
  have row1 := step.owned rowTaken
  have head1 := step.owned headerTaken
  have finish {w : Nat → Word} {out : Memory} {j : Nat} (env : ParseHost p lib H cell kind v out)
      (stores : Changes [(a, 32)] m2 out) (regs : ItemRegs r h w) (w19 : w 19 = e + 24#64)
      (first : readLE out a 8 = b)
      (last' : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + (tail.length - x.toNat)))
      (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
      (place : j = pos + x.toNat ∨ j = 0 ∧ tail.length = x.toNat) :
      Leads p lib ⟨coreRV64ReadTxBase + 1076#64, w, out⟩
        (ItemDone p lib H cell kind v r a b h e size rest heap) := by
    have changes := all.trans (changes_parts stores (by simpa using .inl .refl))
    have more := Since.changes (H := H) changes own
    have data' : Copy m out b b size :=
      changes_copy changes (by simpa using ⟨off, blockBytes, by region⟩)
    have rows := more.copy row1 (by simpa using ⟨by region, blockRow, by region⟩)
    have heads := more.copy head1 (by simpa using ⟨by region, blockHeader, by region⟩)
    have size' : y.val.length = x.toNat := by rw [value]; simp; omega
    refine .done (.inl ⟨y, _, decoded, bytes_takes good, rfl, ⟨env, regs, w19,
      StreamBlock.advance feed.place spells fit enough data' (more.owned objectTaken)
        (more.owned dataTaken) first last' next place, pair.since more ?_,
      (step.trans more (by simp) ?_).less ?_, by rv_fact⟩,
      made_item (d := d) (by rv_fact) (by rw [size']; rv_fact) ?_ ?_ ?_ ?_ ?_⟩)
    · simpa using ⟨eight, blockPair, by region⟩
    · simpa using ⟨.inl (.inl .refl), .inr block.fresh, .inl (.inr (.inr (.inr .refl)))⟩
    · have := size_takes found
      simp only [List.length_drop]
      unfold units
      omega
    · rw [value]
      exact (spells.take _).copied (copy_keep arrived stores (by simpa using blockStream.symm))
        (by simp)
    · rw [size']
      exact ⟨Nat.mod_one _, block.owned.read⟩
    · omega
    · rw [size']
      exact more.owned block.taken
    · rw [size']
      exact block.fresh
  have code' := env.code .readTx
  rv_run code'
  rw [add_sub_cancel_word]
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : tail.length = x.toNat := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    rv_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · bv_omega
    rv_run code'
    refine leads_branch (fun lt => absurd lt (by simp)) fun _ => ?_
    refine finish (j := 0) ‹_› ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ (.inr ⟨rfl, full⟩) <;>
      try rv_fact
    simp [full]
  · rv_run code'
    refine leads_branch (fun lt => absurd lt (by simp)) fun _ => ?_
    refine finish (j := pos + x.toNat) ‹_› ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_
      (.inl rfl) <;>
      try rv_fact
    rw [show pos + x.toNat + (tail.length - x.toNat) = pos + tail.length by omega]

end BtcLean.Impl.ISA.RV64.Parse
