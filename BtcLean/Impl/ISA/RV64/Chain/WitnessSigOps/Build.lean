import BtcLean.Impl.ISA.RV64.Chain.CopyBytes
import BtcLean.Impl.ISA.RV64.Chain.MallocCalls
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Ask
import BtcLean.Impl.ISA.RV64.Chain.TempPlace
import BtcLean.Impl.ISA.RV64.Chain.WitnessSigOps.Start

/-!
# The witness script that Core builds

`WitnessSigOps` copies the last item of the witness into a script object on its
stack.

Checked claims:

* `itemPlace`: the object, or a block of `malloc`, has place for the bytes.
* `itemCopy`: after the copy loop the object is a script with the bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {cell b d : Word} {program item : List UInt8} {witness : List (List UInt8)} {v c n cost : Nat}
  {m mid heap : Memory}

set_option maxRecDepth 65536 in
/-- One round of the copy. -/
theorem itemByte {src : Word} {i n : Nat} (code : Linked p CoreConnectRV64.image heap)
    (ready : CopyReady p d src n i u) (off : Apart (d, n) (src, n)) (lt : i < n) :
    Leads p lib ⟨coreRV64WitnessSigOpsBase + 136#64, u, heap⟩
      (CopyRound d src (coreRV64WitnessSigOpsBase + 136#64)
        (coreRV64WitnessSigOpsBase + 152#64) n i u heap) := by
  obtain ⟨from_, to_, u14, u15, u12⟩ := ready
  have code' := code .witnessSigOps
  have gap : Apart (d + BitVec.ofNat 64 i, 1) (src + BitVec.ofNat 64 i, 1) :=
    ((off.mono_right (part_slice (by omega))).symm.mono_right (part_slice (by omega))).symm
  have step (a : Word) : a + (BitVec.ofNat 64 i + 1#64) = a + BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.ofNat_add]
  rv_run code' 136 152
  rw [step, step]
  refine .done ⟨?_, by dsimp only; region, by dsimp only; rv_fact; exact clip_byte _ _,
    by dsimp only; rv_fact, by dsimp only; rv_fact, by dsimp only [copyKept]; rv_keeps⟩
  by_cases last : d + BitVec.ofNat 64 (i + 1) = d + BitVec.ofNat 64 n
  · rw [ite_eq_left last, ite_eq_left last]
    rfl
  · rw [ite_eq_right last, ite_eq_right last]
    rfl

/-- The function has a place for the item. The place gets the bytes from `s`. -/
def ItemPlaced (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (item : List UInt8) (m : Memory) (s d : Word) (u : Nat → Word)
    (heap : Memory) : Prop :=
  u 2 = r 2 - 112#64 ∧ u 8 = cell ∧ u 10 = r 2 - 104#64 ∧
    Keeps [3, 4, 22, 23, 24, 25, 26, 27] u r ∧ ItemSaved p lib cell r heap ∧
    Since H [] [(r 2 - 4208#64, 4208)] item.length m heap ∧ BytesAt p s item heap ∧
    TempPlace p H (r 2 - 4208#64, 4208) m (r 2 - 104#64) item.length d heap

set_option maxRecDepth 65536 in
/-- The place for the item. -/
theorem itemPlace (cover : lib.Covers (heapLibrary H))
    (site : ItemSite p H r v program b c witness m) (last : witness.getLast? = some item)
    {t : State} (now : ItemFound p lib cell r item m t) :
    Leads p lib t (Reached (coreRV64WitnessSigOpsBase + 124#64) fun q out => ∃ s d,
      ItemPlaced p lib H cell r item m s d q out ∧ q 15 = d ∧ q 9 = s ∧
        q 18 = BitVec.ofNat 64 item.length ∧ q 20 = s + BitVec.ofNat 64 item.length ∧
        q 19 = BitVec.ofNat 64 (if item.length ≤ 28 then item.length else item.length + 29)) := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, u2, u8, u20, u21, kept, saved, old, text⟩ := now
  dsimp only at at_ u2 u8 u20 u21 kept saved old text
  subst at_
  obtain ⟨link, stack, taken, version, few, object, vector, off, items, small, room⟩ := site
  simp only [last, Option.getD_some] at small room
  obtain ⟨s, u9⟩ : ∃ s, u 9 = s := ⟨_, rfl⟩
  rw [u9] at u20 text
  have code' := saved.code .witnessSigOps
  have limit : item.length < 2 ^ 28 + 1 := Nat.lt_succ_of_le small
  replace old := fun _ : Unit => old
  rv_run code' 124 220
  rw [add_sub_cancel_word, sext_word (by omega), toNat_small (by omega)]
  refine leads_pause (known := fun mid => Changes [(r 2 - 104#64, 32)] heap mid ∧
    BytesAt p s item mid) ⟨by region, text⟩ ?_
  rintro mid ⟨stores, text⟩
  have part : Part (r 2 - 104#64, 32) (r 2 - 4208#64, 4208) := by region
  have start := Since.changes (H := H) (old ()) (by simpa using taken)
  have mine := start.owned (a := r 2 - 4208#64) (n := 4208) taken
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have saved := saved.copied still (changes_copy stores (by simpa using by region))
  have since := start.trans (Since.changes stores (by simpa using taken_part mine part)) (by simp)
    (by simpa using .inl part)
  clear start mine still stores
  have code' := saved.code .witnessSigOps
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rv_run code' 124
    refine reached ⟨s, r 2 - 104#64, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps, saved,
      since.less (Nat.zero_le _), text, .inline (by region) yes part taken⟩, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, ?_⟩
    rw [ite_eq_left yes]
    rv_fact
  · rv_run code' 124
    rw [up_down (by omega)]
    have host := saved.host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
    have pos : 0 < item.length := by omega
    have room' : ∃ k, H.room mid (k + units item.length) := by
      obtain ⟨k, all⟩ := room
      refine ⟨k, since.room _ (room_fewer (n := item.length - units item.length) ?_)⟩
      have := units_le pos
      rwa [show k + units item.length + (0 + 0) + (item.length - units item.length) =
        k + item.length by omega]
    rv_heap (leads_malloc (n := item.length) cover) with q out same keeps _
    have grant : H.Grant [(r 2 - 112#64 - 4096#64, 4096)] mid out item.length (q 10) := by
      assumption
    rw [show r 2 - 112#64 - 4096#64 = r 2 - 4208#64 by rw [BitVec.sub_sub]; rfl] at grant
    obtain ⟨d, q10⟩ : ∃ d, q 10 = d := ⟨_, rfl⟩
    rw [q10] at grant
    have low : Part (r 2 - 4208#64, 4096) (r 2 - 4208#64, 4208) := by region
    have step := Since.grant grant
    have saved := saved.copied (by assumption) (step.copy
      (taken_part (since.owned taken) (by region)) (by simpa using by region))
    have all := since.trans step (by simp) (by simpa using .inl low)
    have code' := saved.code .witnessSigOps
    rv_run code' 124
    refine leads_branch (fun yes => absurd yes grant.nonzero) fun _ => ?_
    rv_run code' 124
    rw [show BitVec.ofNat 64 item.length + 29#64 = BitVec.ofNat 64 (item.length + 29) from
      (BitVec.ofNat_add ..).symm, sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    refine leads_pause (known := fun fin => Changes [(r 2 - 104#64, 12)] out fin ∧
      readLE fin (r 2 - 104#64) 8 = d ∧ BytesAt p s item fin) ⟨by region, by rv_fact, text⟩ ?_
    rintro fin ⟨stores, ptr, text⟩
    have part : Part (r 2 - 104#64, 12) (r 2 - 4208#64, 4208) := by region
    have last := Since.changes (H := H) stores (by simpa using taken_part (all.owned taken) part)
    have saved := saved.copied (changes_frozen stores (by simpa using by region))
      (changes_copy stores (by simpa using by region))
    have done := all.trans last (by simp) (by simpa using .inl part)
    have place : TempPlace p H (r 2 - 4208#64, 4208) m (r 2 - 104#64) item.length d fin := by
      refine .block grant since (by omega) (by region) taken
        last ptr
    refine reached ⟨s, d, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_keeps, saved,
      done.less ?_, text, place⟩, by rv_fact, by rv_fact, by rv_fact, by rv_fact, ?_⟩
    · have := units_le pos
      omega
    · rw [ite_eq_right no]
      rv_fact

set_option maxRecDepth 65536 in
/-- The copy of the item. -/
theorem itemCopy {s : Word} (site : ItemSite p H r v program b c witness m)
    (few : item.length < 2 ^ 30) (at_ : ItemPlaced p lib H cell r item m s d u heap)
    (u15 : u 15 = d) (u9 : u 9 = s) (u18 : u 18 = BitVec.ofNat 64 item.length)
    (u20 : u 20 = s + BitVec.ofNat 64 item.length)
    (u19 : u 19 = BitVec.ofNat 64 (if item.length ≤ 28 then item.length else item.length + 29)) :
    Leads p lib ⟨coreRV64WitnessSigOpsBase + 124#64, u, heap⟩
      (Reached (coreRV64WitnessSigOpsBase + 152#64) fun q out =>
        ItemPlaced p lib H cell r item m s d q out ∧
          TempScript p H (r 2 - 104#64) item d out) := by
  obtain ⟨u2, u8, u10, kept, saved, since, text, place⟩ := at_
  have taken := site.taken
  have stack := site.stack
  have code' := saved.code .witnessSigOps
  rv_run code' 136 152
  refine leads_pause (known := fun mid => Changes [(r 2 - 76#64, 4)] heap mid ∧
    readLE mid (r 2 - 76#64) 4 = BitVec.ofNat 64 (if item.length ≤ 28 then item.length
      else item.length + 29) ∧ BytesAt p s item mid) ⟨by region, ?_, text⟩ ?_
  · rv_fact
    exact size_field few
  rintro mid ⟨stores, size, text⟩
  have part : Part (r 2 - 76#64, 4) (r 2 - 4208#64, 4208) := by region
  have step := Since.changes (H := H) stores (by simpa using taken_part (since.owned taken) part)
  have saved := saved.copied (changes_frozen stores (by simpa using by region))
    (changes_copy stores (by simpa using by region))
  have since := since.trans step (by simp) (by simpa using .inl part)
  have place := place.after step fun _ => by
    have := changes_copy stores (a := r 2 - 104#64) (n := 8) (by simpa using by region)
    rv_fact
  clear stores step
  have finish (q : Nat → Word) (out : Memory) (stores : Changes [(d, item.length)] mid out)
      (same : Spells d item out) (q2 : q 2 = r 2 - 112#64) (q8 : q 8 = cell)
      (q10 : q 10 = r 2 - 104#64) (rest : Keeps [3, 4, 22, 23, 24, 25, 26, 27] q r) :
      ItemPlaced p lib H cell r item m s d q out ∧ TempScript p H (r 2 - 104#64) item d out := by
    have still := changes_frozen (p := p) stores (by simpa using place.own.write)
    have step := Since.changes (H := H) stores (by simpa using place.used since)
    have saved := saved.copied still (changes_copy stores (by
      simpa using place.off (by region) (by region)))
    have size : readLE out (r 2 - 76#64) 4 = readLE mid (r 2 - 76#64) 4 := by
      have := changes_copy stores (a := r 2 - 76#64) (n := 4)
        (by simpa using place.off (by region) (by region))
      rv_fact
    have place' := place.fill since stores
    have since := since.trans step (by simp) (by simpa using place.part)
    exact ⟨⟨q2, q8, q10, rest, saved, since, text.frozen still, place'⟩,
      place'.script (by rv_fact) same⟩
  by_cases empty : item = []
  · subst empty
    rw [ite_eq_left (by simp)]
    exact reached (finish _ _ .refl (fun i lt => absurd lt (Nat.not_lt_zero i)) (by rv_fact)
      (by rv_fact) (by rv_fact) (by rv_keeps))
  have pos : 0 < item.length := List.length_pos_iff.mpr empty
  rw [ite_eq_right (ends_apart pos (by omega))]
  have away : Apart (d, item.length) (s, item.length) :=
    apart_fixed text.given.fixed place.own.write .refl .refl
  refine (leads_copyBytes pos (fun i w now lt still ready => itemByte (saved.code.frozen still)
    ready away lt) text.given.shown text.same away place.own place.wrap (by rv_fact) (by rv_fact)
    (by rv_fact)).mono ?_
  rintro ⟨pc, q, out⟩ ⟨at_, stores, same, all⟩
  dsimp only at at_ stores same all
  subst at_
  refine ⟨rfl, finish q out stores same ?_ ?_ ?_ ?_⟩
  all_goals try (refine (all _ (by decide)).trans ?_; rv_fact)
  refine fun k mem => (all k (by revert k; decide)).trans ?_
  revert k mem
  change Keeps [3, 4, 22, 23, 24, 25, 26, 27] _ r
  rv_keeps

end BtcLean.Impl.ISA.RV64.Chain
