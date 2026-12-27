import BtcLean.Impl.ISA.X86.Parse.ItemGrow
import BtcLean.Impl.ISA.X86.Parse.ReadScript

/-!
  # The bytes of one witness item in Core on x86-64

  Checked claims:
  * `itemData`: the code copies the bytes of an item from the stream to its
    block, or throws if there are too few.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part part_slice shown_slice Spells copy_keep
  changes_copy changes_parts add_sub_cancel_word copy_trans)
open BtcLean.Impl.ISA.RV64.Parse (PairAt StreamAt StreamBlock ItemBlock RowBlock itemLayout Made
  made_item Room scriptRoom failRoom streamLimit readSize sizeLimit readBytes takeBytes bytes_some
  bytes_takes bytes_none size_takes)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h e d base :
  Word} {size goal n len k : Nat} {rest tail : List UInt8} {heap m : Memory}
  {r u : Nat → Word} {g : Flags} {x : UInt64}

set_option maxRecDepth 65536 in
/-- The read of the bytes, the end of the round and the test for the end of the
batch. -/
theorem itemData (site : ReaderSite p r l a b h size 4824 4832 24)
    (spot : RowSpot H r a b h size 4824 4832 24 e heap)
    (stackTaken : H.Owned heap (r 4 - 4824#64) 4832) (headerTaken : H.Owned heap h 24)
    (feed0 : StreamAt (user p) H a b size rest heap) (pair0 : PairAt (user p) H (r 7) a heap)
    (left : Room H heap scriptRoom) (found : readSize rest = some (x, tail))
    (limit : x.toNat ≤ sizeLimit) (start : base + BitVec.ofNat 64 (24 * len) = e)
    (small24 : 24 * (len + 1) < 2 ^ 63) (word : goal < 2 ^ 64) (begin_ : readLE heap h 8 = base)
    (s : ItemOpen p lib H fs kind v r a b h e d size goal n k x tail heap u m) :
    Leads p lib ⟨coreAMD64ReadTxBase + 1621#64, u, g, m, fs⟩
      (ItemDone p lib H fs kind v r a b h e size goal n len rest heap) := by
  have ⟨mid, positive, small, part, ⟨first, last, stop, block⟩, u3, u5, u12, u14⟩ := s
  have ⟨env, u4, u13, df, slots, feed, pair, step, vend⟩ := mid
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨_, _, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have ⟨⟨place, data, off, few⟩, objectTaken, dataTaken, pos, fit, sfirst, slast, next,
    spells⟩ := feed
  have ⟨pairShown, pairTaken, target⟩ := pair
  have ⟨pairSlot, itemSlot, inputSlot, goalSlot, countSlot⟩ := slots
  change Owned (reads p) (writes p) 8 (a, 32) at place
  change Shown (reads p) 1 (b, size) at data
  change Shown (reads p) 8 (r 7, 16) at pairShown
  unfold streamLimit at few
  unfold sizeLimit at limit
  have stack1 := step.owned stackTaken
  have head1 := step.owned headerTaken
  have row1 := step.owned rowTaken
  have begun : readLE m h 8 = base := by
    have front := step.copy (taken_part headerTaken (show Part (h, 8) _ by region))
      (by simpa using ⟨five.symm.mono_right (show Part (h, 8) (h, 24) by region),
        show Apart (h + 8#64, 8) (h, 8) by region,
        offHeader.mono_right (show Part (h, 8) (h, 24) by region),
        (three.mono (show Part (r 4 - 4824#64, 4568) (r 4 - 4824#64, 4832) by region)).mono_right
          (show Part (h, 8) (h, 24) by region)⟩)
    x_fact
  have owned := block.owned
  have high := block.low
  have blockStack := (block.apart stackTaken).symm
  have blockRow := block.apart rowTaken
  have blockHeader := block.apart headerTaken
  have blockStream := block.apart feed0.objectTaken
  have blockBytes := block.apart feed0.dataTaken
  have blockPair := block.apart pair0.taken
  have code' := code .readTx
  x_run code'
  have wide : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 k)) = BitVec.ofNat 64 k :=
    wide_short (by omega)
  simp only [wide, ← BitVec.ofNat_add]
  refine leads_branch (fun carry => ?_) fun _ => ?_
  · bv_omega
  x_run code'
  rw [add_sub_cancel_word]
  refine leads_branch (fun short => ?_) fun fits => ?_
  · rw [toNat_small (by omega), toNat_small (by omega)] at short
    have none : readBytes rest = none := by
      rw [readBytes, found]
      exact ite_eq_right (by dsimp only; omega)
    have room : Room H m (failRoom + 1) := left.after step (by unfold scriptRoom units; omega)
    x_fail .readTx using code fail from stack1, room
    exact .inr ⟨bytes_none (feed0.short.trans (by decide)) none, thrown⟩
  rw [toNat_small (by omega), toNat_small (by omega)] at fits
  have enough : k ≤ tail.length := by omega
  obtain rfl : k = x.toNat := by omega
  have good : readBytes rest = some (tail.take x.toNat, tail.drop x.toNat) := by
    rw [readBytes, found]
    exact ite_eq_left enough
  obtain ⟨y, value, decoded⟩ := bytes_some good
  have took := bytes_takes good
  have src : Shown (reads p) 1 (b + BitVec.ofNat 64 pos, x.toNat) :=
    shown_slice data (by omega)
  have offSrc : Apart (r 4 - 4824#64, 4832) (b + BitVec.ofNat 64 pos, x.toNat) :=
    two.mono_right (part_slice (by omega))
  have offBlock : Apart (d, x.toNat) (b + BitVec.ofNat 64 pos, x.toNat) :=
    blockBytes.mono_right (part_slice (by omega))
  x_run code'
  x_call (leads_copy (n := x.toNat) bytes (small := by omega)) with q m2 changes ⟨_, copied⟩
  have all : Changes [(a, 32), (d, x.toNat), (r 4 - 4824#64, 4512)] m m2 := by region
  have arrived : Copy m m2 d (b + BitVec.ofNat 64 pos) x.toNat := copy_trans copied
    (changes_copy (rs := [(r 4 - 320#64, 8)]) (by region) (by simpa using by region))
  have own : ∀ q ∈ [(a, 32), (d, x.toNat), (r 4 - 4824#64, 4512)], H.Owned m q.1 q.2 := by
    simpa using ⟨objectTaken, block.taken, taken_part stack1 (by region)⟩
  have finish {w : Nat → Word} {f' : Flags} {out : Memory} {j : Nat}
      (env' : ParseHost p lib H fs kind v (storeLE 8 out (r 4 - 296#64) (e + 24#64)))
      (stores : Changes [(a, 32)] m2 out) (w4 : w 4 = r 4 - 312#64) (w13 : w 13 = e + 24#64)
      (wdf : Forward w) (first' : readLE out a 8 = b)
      (last' : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + (tail.length - x.toNat)))
      (next' : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
      (place' : j = pos + x.toNat ∨ j = 0 ∧ tail.length = x.toNat) :
      Leads p lib ⟨if (BitVec.ofNat 64 goal).toNat ≤
          ((e + 24#64 - base).sshiftRight 3 * 12297829382473034411#64).toNat then
          coreAMD64ReadTxBase + 1968#64 else coreAMD64ReadTxBase + 1328#64, w, f',
          storeLE 8 out (r 4 - 296#64) (e + 24#64), fs⟩
        (ItemDone p lib H fs kind v r a b h e size goal n len rest heap) := by
    have changes := all.trans (changes_parts stores (by simpa using .inl .refl))
    have more := Since.changes (H := H) changes own
    have data' : Copy m out b b size :=
      changes_copy changes (by simpa using ⟨off, blockBytes, by region⟩)
    have rows := more.copy row1 (by simpa using ⟨by region, blockRow, by region⟩)
    have headers := more.copy (taken_part head1 (show Part (h + 8#64, 8) (h, 24) by region))
      (by simpa using ⟨by region, blockHeader.mono_right (by region), by region⟩)
    have size' : y.val.length = x.toNat := by rw [value]; simp; omega
    have slots' : ItemSlots r h e goal n out := slots.copied
      (more.copy (taken_part stack1 (show Part (r 4 - 304#64, 48) _ by region))
        (by simpa using ⟨by region, by region, by region⟩))
    have feed' : StreamAt (user p) H a b size (tail.drop x.toNat) out :=
      StreamBlock.advance feed.place spells fit enough data' (more.owned objectTaken)
        (more.owned dataTaken) first' last' next' place'
    have pair' : PairAt (user p) H (r 7) a out :=
      pair.since more (by simpa using ⟨by region, blockPair, by region⟩)
    have total : Since H [] (itemParts r a e ++ [(h + 8#64, 8)])
        (rest.length - (tail.drop x.toNat).length) heap out := by
      refine (step.trans more (by simp) ?_).less ?_ |>.parts ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          forall_eq_or_imp, forall_eq]
        exact ⟨.inl (.inl .refl), .inr block.fresh, .inl (.inr (.inr (.inr (by region))))⟩
      · have := size_takes found
        simp only [List.length_drop]
        unfold units
        omega
      · simp [Part.refl]
    have made : Made H itemLayout (H.taken heap) e y out := by
      refine made_item (d := d) (by x_fact) (by rw [size']; x_fact) ?_ ?_ ?_ ?_ ?_
      · rw [value]
        exact (spells.take _).moved (copy_keep arrived stores (by simpa using blockStream.symm))
          (by simp)
      · rw [size']
        exact ⟨Nat.mod_one _, block.owned.read⟩
      · omega
      · rw [size']
        exact more.owned block.taken
      · rw [size']
        exact block.fresh
    exact itemClosed site spot headerTaken stackTaken start small24 word decoded (by omega)
      slots' feed' pair' total (by x_fact) made w4 w13 wdf env'
  have code' := env.code .readTx
  x_run code'
  rw [add_sub_cancel_word]
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : tail.length = x.toNat := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    x_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · bv_omega
    x_run code'
    refine leads_branch (fun lt => absurd lt (by simp)) fun _ => ?_
    x_run code'
    rw [show r 4 + 18446744073709551320#64 = r 4 - 296#64 by x_fact] at env ⊢
    refine finish (j := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inr ⟨rfl, full⟩)
    · exact env
    · region
    · x_fact
    · x_fact
    · x_fact
    · x_fact
    · rw [full]
      simp only [Nat.sub_self, Nat.add_zero, BitVec.add_zero]
      x_fact
    · x_fact
  · x_run code'
    refine leads_branch (fun _ => ?_) fun lt => absurd (by simp) lt
    x_run code'
    rw [show r 4 + 18446744073709551320#64 = r 4 - 296#64 by x_fact] at env ⊢
    refine finish (j := pos + x.toNat) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl rfl)
    · exact env
    · region
    · x_fact
    · x_fact
    · x_fact
    · x_fact
    · rw [show pos + x.toNat + (tail.length - x.toNat) = pos + tail.length by omega]
      x_fact
    · x_fact

end BtcLean.Impl.ISA.X86.Parse
