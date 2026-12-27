import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.X86.Parse.ItemMid
import BtcLean.Impl.ISA.X86.Parse.Parsed

/-!
  # The end of one round of Core's witness loop on x86-64

  Checked claims:
  * `item_count`: the division of the used bytes gives the number of items.
  * `itemClosed`: behind the test for the end of the batch, the round is done.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part count_rows)
open BtcLean.Impl.ISA.RV64.Parse (PairAt StreamAt itemLayout Made)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h e d : Word}
  {size goal n len : Nat} {rest tail : List UInt8} {heap m : Memory} {r : Nat → Word}
  {g : Flags} {x : CountedList UInt8}

/-- The number of items in `24 * i` bytes. -/
theorem item_count {i : Nat} (small : 24 * i < 2 ^ 63) :
    (BitVec.ofNat 64 (24 * i)).sshiftRight 3 * 12297829382473034411#64 = BitVec.ofNat 64 i :=
  count_rows (k := 3) (i := 12297829382473034411) (by decide) small

/-- The round is done. The code has stored the place of the next item. -/
theorem itemClosed (site : ReaderSite p r l a b h size 4824 4832 24)
    (spot : RowSpot H r a b h size 4824 4832 24 e heap) (headerTaken : H.Owned heap h 24)
    (stackTaken : H.Owned heap (r 4 - 4824#64) 4832)
    (start : d + BitVec.ofNat 64 (24 * len) = e) (small : 24 * (len + 1) < 2 ^ 63)
    (word : goal < 2 ^ 64) (decoded : Codec.decode rest = some (x, tail))
    (took : tail.length + 1 ≤ rest.length)
    (slots : ItemSlots r h e goal n m) (feed : StreamAt (user p) H a b size tail m)
    (pair : PairAt (user p) H (r 7) a m)
    (step : Since H [] (itemParts r a e ++ [(h + 8#64, 8)]) (rest.length - tail.length) heap m)
    (last : readLE m (h + 8#64) 8 = e + 24#64)
    (made : Made H itemLayout (H.taken heap) e x m) {w : Nat → Word} (u4 : w 4 = r 4 - 312#64)
    (u13 : w 13 = e + 24#64) (df : Forward w)
    (env' : ParseHost p lib H fs kind v (storeLE 8 m (r 4 - 296#64) (e + 24#64))) :
    Leads p lib ⟨if (BitVec.ofNat 64 goal).toNat ≤
        ((e + 24#64 - d).sshiftRight 3 * 12297829382473034411#64).toNat then
        coreAMD64ReadTxBase + 1968#64 else coreAMD64ReadTxBase + 1328#64, w, g,
        storeLE 8 m (r 4 - 296#64) (e + 24#64), fs⟩
      (ItemDone p lib H fs kind v r a b h e size goal n len rest heap) := by
  have count : ((e + 24#64 - d).sshiftRight 3 * 12297829382473034411#64).toNat = len + 1 := by
    have used : e + 24#64 - d = BitVec.ofNat 64 (24 * (len + 1)) := by
      rw [← start, show 24 * (len + 1) = 24 * len + 24 by omega, BitVec.ofNat_add]
      generalize BitVec.ofNat 64 (24 * len) = z
      bv_omega
    rw [used, item_count small, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have ⟨stores, slot⟩ : Changes [(r 4 - 296#64, 8)] m (storeLE 8 m (r 4 - 296#64) (e + 24#64)) ∧
      readLE (storeLE 8 m (r 4 - 296#64) (e + 24#64)) (r 4 - 296#64) 8 = e + 24#64 :=
    ⟨by region, by x_fact⟩
  generalize storeLE 8 m (r 4 - 296#64) (e + 24#64) = out at env' stores slot ⊢
  have own := step.owned (taken_part stackTaken (show Part (r 4 - 296#64, 8) _ by region))
  have own' := step.owned stackTaken
  have more : Since H [] [(r 4 - 296#64, 8)] 0 m out := .changes stores (by simpa using own)
  have rows := more.copy (step.owned rowTaken) (by simpa using by region)
  have feed' := feed.since more (by simpa using by region) (by simpa using by region)
  have slots' : ItemSlots r h (e + 24#64) goal n out := by
    have ⟨one, _, three, four, five⟩ := slots
    have front := more.copy (taken_part own' (show Part (r 4 - 304#64, 8) _ by region))
      (by simpa using by region)
    have back := more.copy (taken_part own' (show Part (r 4 - 288#64, 32) _ by region))
      (by simpa using by region)
    exact ⟨by x_fact, slot, by x_fact, by x_fact, by x_fact⟩
  have total : Since H [] [(a, 32), (h + 8#64, 8), (e, 24), (r 4 - 4824#64, 4568)]
      (rest.length - tail.length) heap out :=
    (step.trans more (by simp) (by
      simpa using .inl (.inr (.inr (.inl (by region)))))).less (by omega) |>.parts
      (by simp [Part.refl])
  have first := more.copy (step.owned (taken_part headerTaken (b := h + 8#64) (k := 8)
    (by region))) (by simpa using by region)
  have mid : ItemMid p lib H fs kind v r a b h e (e + 24#64) size goal n heap
      (rest.length - tail.length) tail w out :=
    ⟨env', u4, u13, df, slots', feed', pair.since more (by simpa using by region), total,
      by x_fact⟩
  refine .done (.inl ⟨x, tail, decoded, took, ?_, rfl, mid, ?_⟩)
  · change (if _ then _ else _) = _
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt word]
  · refine made.since more (fun q mem y hit => ?_) (fun i lt _ => rows i lt)
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    subst mem
    exact (taken_part stackTaken (show Part (r 4 - 296#64, 8) _ by region)).hit
      (r := (r 4 - 296#64, 8)) hit

end BtcLean.Impl.ISA.X86.Parse
