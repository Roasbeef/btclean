import BtcLean.Impl.ISA.RV64.Chain.TempPlace
import BtcLean.Impl.ISA.X86.Chain.CopyIndex
import BtcLean.Impl.ISA.X86.Chain.MallocCalls
import BtcLean.Impl.ISA.X86.Chain.WitnessSigOps.Start

/-!
# The witness script that Core builds on x86-64

`WitnessSigOps` copies the last item of the witness into a script object on its
stack.

Checked claims:

* `itemPlace`: the object, or a block of `malloc`, has place for the bytes.
* `itemCopy`: after the copy loop the object is a script with the bytes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt Since Spells TempPlace TempScript add_sub_cancel_word
  changes_copy changes_frozen ends_apart room_fewer taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {r u : Nat → Word}
  {f g : Flags} {b s d : Word} {program item : List UInt8} {witness : List (List UInt8)}
  {v c : Nat} {m heap : Memory}

/-- The function has a place for the item. The place gets the bytes from `s`. -/
def ItemPlaced (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (item : List UInt8) (m : Memory) (s d : Word) (u : Nat → Word) (heap : Memory) : Prop :=
  u 4 = r 4 - 88#64 ∧ Forward u ∧ u 7 = r 4 - 72#64 ∧ Keeps [13, 14, 15] u r ∧
    ItemFrame p fs r m heap ∧ Since H [] [(r 4 - 4200#64, 4200)] item.length m heap ∧
    BytesAt (user p) s item heap ∧
    TempPlace (user p) H (r 4 - 4200#64, 4200) m (r 4 - 72#64) item.length d heap

/-- The place is apart from the saved registers and the return address. -/
theorem ItemPlaced.away (h : ItemPlaced p H fs r item m s d u heap)
    (taken : H.Owned m (r 4 - 4200#64) 4208) : Apart (d, item.length) (r 4 - 32#64, 40) := by
  obtain ⟨-, -, -, -, -, -, -, place⟩ := h
  rcases place.place with ⟨le, rfl⟩ | ⟨_, _, _, _, fresh⟩
  · have gap : Apart (r 4 - 72#64, 28) (r 4 - 32#64, 40) := by region
    exact (gap.symm.mono_right (.head le)).symm
  · exact (fresh.apart (a := r 4 - 4200#64) (n := 4208) taken).mono_right (by region)

set_option maxRecDepth 65536 in
/-- The place for the item. -/
theorem itemPlace (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : ItemSite p H r v program b c witness m) (last : witness.getLast? = some item)
    {t : State} (now : ItemFound p fs r item m t) :
    Leads p lib t (Reached (coreAMD64WitnessSigOpsBase + 161#64) fs fun q out => ∃ s d,
      ItemPlaced p H fs r item m s d q out ∧ q 0 = d ∧ q 3 = s ∧
        q 12 = s + BitVec.ofNat 64 item.length ∧ (q 2).setWidth 32 =
          BitVec.ofNat 32 (if item.length ≤ 28 then item.length else item.length + 29)) := by
  obtain ⟨pc, u, g, heap, seg⟩ := t
  obtain ⟨at_, tls, u4, df', u12, kept, frame, old, text⟩ := now
  dsimp only at at_ tls u4 df' u12 kept frame old text
  subst at_
  obtain rfl := tls.symm
  obtain ⟨link, df, stack, top, taken, version, few, object, vector, off, items, small, room⟩ :=
    site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  simp only [last, Option.getD_some] at small room
  obtain ⟨s, u3⟩ : ∃ s, u 3 = s := ⟨_, rfl⟩
  rw [u3] at u12 text
  have code' := frame.code .witnessSigOps
  have limit : item.length < 2 ^ 28 + 1 := Nat.lt_succ_of_le small
  replace old := fun _ : Unit => old
  x_run code' 288 161
  rw [add_sub_cancel_word, narrow_ofNat, toNat_small32 (by omega)]
  refine leads_pause (known := fun mid => Changes [(r 4 - 72#64, 32)] heap mid ∧
    BytesAt (user p) s item mid) ⟨by region, text⟩ ?_
  rintro mid ⟨stores, text⟩
  have part : Part (r 4 - 72#64, 32) (r 4 - 4200#64, 4200) := by region
  have more : Part (r 4 - 4200#64, 4200) (r 4 - 4200#64, 4208) := .head (by decide)
  have start := Since.changes (H := H) (old ()) (by simpa using taken_part taken more)
  have mine := start.owned (a := r 4 - 4200#64) (n := 4208) taken
  have frame := frame.copied host (changes_frozen (p := user p) stores (by simpa using by region))
    (changes_copy stores (by simpa using by region))
  have since := start.trans
    (Since.changes stores (by simpa using taken_part mine (part.trans more))) (by simp)
    (by simpa using .inl part)
  have code' := frame.code .witnessSigOps
  have object : Owned (reads p) (writes p) 8 (r 4 - 72#64, 32) := by region
  clear start mine stores
  refine leads_branch (fun yes => ?_) fun no => ?_
  · x_run code' 161
    refine reached ⟨s, r 4 - 72#64, ⟨by x_fact, by x_fact, by x_fact, by x_keeps, frame,
      since.less (Nat.zero_le _), text, .inline object yes part (taken_part taken more)⟩,
      by x_fact, by x_fact, by x_fact, ?_⟩
    rw [ite_eq_left yes]
    x_fact
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  · x_run code' 161
    rw [narrow_ofNat, wide_small (by omega)]
    refine leads_pause (known := fun out => Changes [(r 4 - 96#64, 8)] mid out ∧
      readLE out (r 4 - 96#64) 8 = 8552222#64 ∧ BytesAt (user p) s item out)
      ⟨by region, by x_fact, text⟩ ?_
    rintro mid ⟨stores, ret, text⟩
    have part : Part (r 4 - 96#64, 8) (r 4 - 4200#64, 4200) := by region
    have mine := since.owned (a := r 4 - 4200#64) (n := 4208) taken
    have frame := frame.copied host (changes_frozen (p := user p) stores (by simpa using by region))
      (changes_copy stores (by simpa using by region))
    have since := (since.trans
      (Since.changes stores (by simpa using taken_part mine (part.trans more))) (by simp)
      (by simpa using .inl part)).less (d := 0) (Nat.zero_le _)
    clear mine stores
    have pos : 0 < item.length := by omega
    have room' : ∃ k, H.room mid (k + units item.length) := by
      obtain ⟨k, all⟩ := room
      refine ⟨k, since.room _ (room_fewer (n := item.length - units item.length) ?_)⟩
      have := RV64.Chain.units_le pos
      rwa [show k + units item.length + 0 + (item.length - units item.length) =
        k + item.length by omega]
    have code := frame.code
    x_heap (leads_malloc (H := H) (n := item.length) cover) with q out same keeps grant
    rw [show r 4 + 18446744073709547424#64 = r 4 - 4192#64 by bv_omega] at grant
    obtain ⟨d, q0⟩ : ∃ d, q 0 = d := ⟨_, rfl⟩
    rw [q0] at grant
    have low : Part (r 4 - 4192#64, 4096) (r 4 - 4200#64, 4200) := by region
    have step := Since.grant grant
    have frame := frame.copied host same (step.copy
      (taken_part (since.owned taken) (by region)) (by simpa using by region))
    have all := since.trans step (by simp) (by simpa using .inl low)
    have code' := frame.code .witnessSigOps
    x_run code' 161
    refine leads_branch (fun yes => absurd yes grant.nonzero) fun _ => ?_
    x_run code' 161 293
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    refine leads_pause (known := fun fin => Changes [(r 4 - 72#64, 12)] out fin ∧
      readLE fin (r 4 - 72#64) 8 = d ∧ BytesAt (user p) s item fin)
      ⟨by region, by x_fact, by simpa only [narrow_ofNat] using text⟩ ?_
    rintro fin ⟨stores, ptr, text⟩
    have still := changes_frozen (p := user p) stores (by simpa using by region)
    have part : Part (r 4 - 72#64, 12) (r 4 - 4200#64, 4200) := by region
    have last := Since.changes (H := H) stores
      (by simpa using taken_part (all.owned taken) (part.trans more))
    have frame := frame.copied host still (changes_copy stores (by simpa using by region))
    have done := all.trans last (by simp) (by simpa using .inl part)
    have place : TempPlace (user p) H (r 4 - 4200#64, 4200) m (r 4 - 72#64) item.length d fin :=
      .block grant since (by omega) (by region) (taken_part taken more) last ptr
    refine reached ⟨s, d, ⟨by x_fact, by x_fact, by x_fact, by x_keeps, frame,
      done.less ?_, text, place⟩, by x_fact, by x_fact, by x_fact, ?_⟩
    · have := RV64.Chain.units_le pos
      omega
    · rw [ite_eq_right no]
      x_fact
      rw [← BitVec.ofNat_add, narrow_ofNat]
      exact BitVec.setWidth_setWidth_of_le _ (by decide)

set_option maxRecDepth 65536 in
/-- The copy of the item. -/
theorem itemCopy (host : Host p lib fs) (site : ItemSite p H r v program b c witness m)
    (few : item.length < 2 ^ 30) (at_ : ItemPlaced p H fs r item m s d u heap)
    (u0 : u 0 = d) (u3 : u 3 = s) (u12 : u 12 = s + BitVec.ofNat 64 item.length)
    (u2 : (u 2).setWidth 32 =
      BitVec.ofNat 32 (if item.length ≤ 28 then item.length else item.length + 29)) :
    Leads p lib ⟨coreAMD64WitnessSigOpsBase + 161#64, u, g, heap, fs⟩
      (Reached (coreAMD64WitnessSigOpsBase + 200#64) fs fun q out =>
        ItemPlaced p H fs r item m s d q out ∧ TempScript (user p) H (r 4 - 72#64) item d out) := by
  have away := at_.away site.taken
  obtain ⟨u4, df, u7, kept, frame, since, text, place⟩ := at_
  have more : Part (r 4 - 4200#64, 4200) (r 4 - 4200#64, 4208) := .head (by decide)
  have taken := taken_part site.taken more
  have stack := site.stack
  have code' := frame.code .witnessSigOps
  x_run code' 184 200
  rw [add_sub_cancel_word]
  refine leads_pause (known := fun mid => Changes [(r 4 - 44#64, 4)] heap mid ∧
    readLE mid (r 4 - 44#64) 4 = BitVec.ofNat 64 (if item.length ≤ 28 then item.length
      else item.length + 29) ∧ BytesAt (user p) s item mid) ⟨by region, ?_, text⟩ ?_
  · rw [u2]
    x_fact
    have narrow (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x :=
      BitVec.setWidth_setWidth_of_le x (by decide)
    rw [BitVec.ushiftRight_zero, narrow]
    exact wide_small (by split <;> omega)
  rintro mid ⟨stores, size, text⟩
  have part : Part (r 4 - 44#64, 4) (r 4 - 4200#64, 4200) := by region
  have step := Since.changes (H := H) stores (by simpa using taken_part (since.owned taken) part)
  have frame := frame.copied host (changes_frozen (p := user p) stores (by simpa using by region))
    (changes_copy stores (by simpa using by region))
  have since := since.trans step (by simp) (by simpa using .inl part)
  have place := place.after step fun _ => by
    have := changes_copy stores (a := r 4 - 72#64) (n := 8) (by simpa using by region)
    x_fact
  clear stores step
  have finish (q : Nat → Word) (out : Memory) (stores : Changes [(d, item.length)] mid out)
      (same : Spells d item out) (q4 : q 4 = r 4 - 88#64) (df : Forward q)
      (q7 : q 7 = r 4 - 72#64) (rest : Keeps [13, 14, 15] q r) :
      ItemPlaced p H fs r item m s d q out ∧ TempScript (user p) H (r 4 - 72#64) item d out := by
    have still := changes_frozen (p := user p) stores (by simpa using place.own.write)
    have step := Since.changes (H := H) stores (by simpa using place.used since)
    have frame := frame.copied host still (changes_copy stores (by simpa using away))
    have size : readLE out (r 4 - 44#64) 4 = readLE mid (r 4 - 44#64) 4 := by
      have := changes_copy stores (a := r 4 - 44#64) (n := 4)
        (by simpa using place.off (by region) (by region))
      x_fact
    have place' := place.fill since stores
    have since := since.trans step (by simp) (by simpa using place.part)
    exact ⟨⟨q4, df, q7, rest, frame, since, text.frozen still, place'⟩,
      place'.script (by x_fact) same⟩
  by_cases empty : item = []
  · subst empty
    rw [ite_eq_left (by simp)]
    exact reached (finish _ _ .refl (fun i lt => absurd lt (Nat.not_lt_zero i)) (by x_fact)
      (by x_fact) (by x_fact) (by x_keeps))
  have pos : 0 < item.length := List.length_pos_iff.mpr empty
  rw [ite_eq_right fun eq => ends_apart pos (by omega) eq.symm]
  have code' := frame.code .witnessSigOps
  x_run code' 184
  refine from_there (leads_indexLoop (kept := [4, 7, 13, 14, 15]) (v := u)
    (done := coreAMD64WitnessSigOpsBase + 200#64) (j := 2) (k := 6) (s := 3) (t := 0) pos
    (fun i u g heap lt same from_ to_ now => ?_) text place.own place.wrap
    ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩) ?_
  · obtain ⟨u2, u6, u3, u0, df, same_⟩ := now
    have code' := (frame.code.frozen same) .witnessSigOps
    x_run code' 200 184
    refine copied_byte lt (by omega) (by rfl) (by region) (by x_fact; exact clip_byte _ _)
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [↓readPut]
      exact (BitVec.ofNat_add ..).symm
    iterate 4 x_fact
    · x_keeps
  · rintro w g out ⟨stores, same, now⟩
    obtain ⟨w2, w6, w3, w0, df, rest⟩ := now
    exact reached (finish _ _ stores same (by x_fact) df (by x_fact) (by x_keeps))

end BtcLean.Impl.ISA.X86.Chain
