import BtcLean.Impl.ISA.RV64.Chain.CopyBytes
import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Round
import BtcLean.Impl.ISA.RV64.Chain.MallocCalls
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.RV64.Chain.TempPlace

/-!
# The script that Core builds from the last push of an input

`CountWitnessSigOps` copies the data of the last push into a script object on its
stack.

Checked claims:

* `inputPlace`: the object, or a block of `malloc`, has place for the bytes.
* `inputCopy`: after the copy loop the object is a script with the bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {b cell d s stop : Word} {c spent : Nat} {sig lock data : List UInt8}
  {witness : List (List UInt8)} {flags : Flags} {m heap : Memory}

/-- The function has the place `d` for the data of the last push. -/
def InputPlaced (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (data : List UInt8) (m : Memory) (spent : Nat) (b : Word) (c : Nat) (d : Word)
    (u : Nat → Word) (heap : Memory) : Prop :=
  InputRegs cell r u ∧ u 10 = r 2 - 136#64 ∧ InputSaved p lib cell r heap ∧
    ByteVector p H (r 2 - 184#64) [] 0#64 0 heap ∧
    HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 160#64) m spent data b c heap ∧
    TempPlace p H (r 2 - 4416#64, 4416) m (r 2 - 136#64) data.length d heap ∧
    Apart (d, data.length) (b, c)

set_option maxRecDepth 65536 in
/-- The place for the data of the last push. -/
theorem inputPlace (cover : lib.Covers (heapLibrary H))
    (site : InputSite p lib H r flags sig lock s witness m) (regs : InputLoop cell r u)
    (saved : InputSaved p lib cell r heap) (empty : ByteVector p H (r 2 - 184#64) [] 0#64 0 heap)
    (held : HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 160#64) m spent data b c heap)
    (few : spent ≤ sig.length) (short : data.length ≤ sig.length) :
    Leads p lib ⟨coreRV64CountWitnessSigOpsBase + 338#64, u, heap⟩
      (Reached (coreRV64CountWitnessSigOpsBase + 396#64) fun q out => ∃ d,
      InputPlaced p lib H cell r data m (spent + data.length) b c d q out ∧ q 15 = d ∧ q 19 = b ∧
        q 20 = BitVec.ofNat 64 data.length ∧ q 23 = b + BitVec.ofNat 64 data.length ∧
        q 22 = BitVec.ofNat 64 (if data.length ≤ 28 then data.length else data.length + 29)) := by
  have stack := site.stack
  have taken := site.taken
  have small := short.trans site.sigSmall
  have limit : data.length < 2 ^ 28 + 1 := Nat.lt_succ_of_le small
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have first := held.vector.first
  have last := held.vector.last
  have code' := saved.code .countWitnessSigOps
  have emptyAt := fun _ : Unit => empty
  clear empty
  rv_run code' 396 486
  rw [add_sub_cancel_word, sext_word (by omega)]
  refine leads_pause (known := fun mid => Changes [(r 2 - 136#64, 32)] heap mid) (by region) ?_
  rintro mid stores
  have mine := held.since.owned (a := r 2 - 4416#64) (n := 4416) taken
  have part : Part (r 2 - 136#64, 32) (r 2 - 4416#64, 4416) := by region
  have same := changes_frozen (p := p) stores (by simpa using by region)
  have saved := saved.copied same (changes_copy stores (by simpa using by region))
  have empty := vector_still (emptyAt ()) (changes_copy stores (by simpa using by region))
  have held := held.after (Since.changes stores (by simpa using taken_part mine part)) same taken
    (by region) (by simp) (by simpa using .inl ⟨part, by region⟩)
  clear stores same mine first last
  have code' := saved.code .countWitnessSigOps
  rw [toNat_small (by omega)]
  replace emptyAt := fun _ : Unit => empty
  clear empty
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rv_run code' 396
    refine reached ⟨r 2 - 136#64, ⟨⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_keeps⟩, by rv_fact, saved, emptyAt (),
      { held with since := held.since.less (by omega) }, .inline
        (by region) yes part taken, ?_⟩, by rv_fact, by rv_fact, by rv_fact, by rv_fact, ?_⟩
    · exact ((held.away taken).mono_right ((Part.head (by omega)).trans part)).symm
    rw [ite_eq_left yes]
    rv_fact
  · rv_run code' 396 486
    rw [up_down (by omega)]
    have host := saved.host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
    have pos : 0 < data.length := by omega
    have room' : ∃ k, H.room mid (k + units data.length) := by
      obtain ⟨k, all⟩ := site.room
      refine ⟨k, held.since.room _ (room_fewer (n := lock.length + 3 * sig.length +
        (witness.getLast?.getD []).length - units data.length - (spent + 0)) ?_)⟩
      have := units_le pos
      unfold inputCost at all
      rwa [show k + units data.length + (spent + 0) + (lock.length + 3 * sig.length +
        (witness.getLast?.getD []).length - units data.length - (spent + 0)) =
          k + (lock.length + 3 * sig.length + (witness.getLast?.getD []).length) by omega]
    rv_heap (leads_malloc (n := data.length) cover) with q out same keeps _
    have grant : H.Grant [(r 2 - 208#64 - 4096#64, 4096)] mid out data.length (q 10) := by
      assumption
    rw [show r 2 - 208#64 - 4096#64 = r 2 - 4304#64 by rw [BitVec.sub_sub]; rfl] at grant
    obtain ⟨d, q10⟩ : ∃ d, q 10 = d := ⟨_, rfl⟩
    rw [q10] at grant
    have low : Part (r 2 - 4304#64, 4096) (r 2 - 4416#64, 4416) := by region
    have step := Since.grant grant
    have mine := held.since.owned (a := r 2 - 4416#64) (n := 4416) taken
    have saved := saved.copied (by assumption) (step.copy (taken_part mine (by region))
      (by simpa using by region))
    have empty := vector_still (emptyAt ()) (step.copy (taken_part mine (by region))
      (by simpa using by region))
    have apart := (unused_grant grant).apart held.vector.taken
    have before := held.since
    have held := held.after step (by assumption) taken (by region) (by simp)
      (by simpa using .inl ⟨low, by region⟩)
    clear emptyAt
    have code' := saved.code .countWitnessSigOps
    rv_run code' 396 486
    refine leads_branch (fun yes => absurd yes grant.nonzero) fun _ => ?_
    rv_run code' 396 486
    rw [show BitVec.ofNat 64 data.length + 29#64 = BitVec.ofNat 64 (data.length + 29) from
      (BitVec.ofNat_add ..).symm, sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    refine leads_pause (known := fun fin => Changes [(r 2 - 136#64, 12)] out fin ∧
      readLE fin (r 2 - 136#64) 8 = d) ⟨by region, by rv_fact⟩ ?_
    rintro fin ⟨stores, ptr⟩
    have part : Part (r 2 - 136#64, 12) (r 2 - 4416#64, 4416) := by region
    have mine := held.since.owned (a := r 2 - 4416#64) (n := 4416) taken
    have last := Since.changes (H := H) stores (by simpa using taken_part mine part)
    have still := changes_frozen (p := p) stores (by simpa using by region)
    have saved := saved.copied still (changes_copy stores (by simpa using by region))
    have empty := vector_still empty (changes_copy stores (by simpa using by region))
    have held := held.after last still taken (by region) (by simp)
      (by simpa using .inl ⟨part, by region⟩)
    have place : TempPlace p H (r 2 - 4416#64, 4416) m (r 2 - 136#64) data.length d fin :=
      .block grant before (by omega) (by region) taken last ptr
    refine reached ⟨d, ⟨⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_keeps⟩, by rv_fact, saved, empty, { held with since := held.since.less ?_ }, place,
      apart⟩, by rv_fact, by rv_fact, by rv_fact, by rv_fact, ?_⟩
    · have := units_le pos
      omega
    · rw [ite_eq_right no]
      rv_fact

set_option maxRecDepth 65536 in
/-- One round of the copy. -/
theorem inputByte {src : Word} {i n : Nat} (code : Linked p CoreConnectRV64.image heap)
    (ready : CopyReady p d src n i u) (off : Apart (d, n) (src, n)) (lt : i < n) :
    Leads p lib ⟨coreRV64CountWitnessSigOpsBase + 408#64, u, heap⟩
      (CopyRound d src (coreRV64CountWitnessSigOpsBase + 408#64)
        (coreRV64CountWitnessSigOpsBase + 424#64) n i u heap) := by
  obtain ⟨from_, to_, u14, u15, u12⟩ := ready
  have code' := code .countWitnessSigOps
  have gap : Apart (d + BitVec.ofNat 64 i, 1) (src + BitVec.ofNat 64 i, 1) :=
    ((off.mono_right (part_slice (by omega))).symm.mono_right (part_slice (by omega))).symm
  have step (a : Word) : a + (BitVec.ofNat 64 i + 1#64) = a + BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.ofNat_add]
  rv_run code' 408 424
  rw [step, step]
  refine .done ⟨?_, by dsimp only; region, by dsimp only; rv_fact; exact clip_byte _ _,
    by dsimp only; rv_fact, by dsimp only; rv_fact, by dsimp only [copyKept]; rv_keeps⟩
  by_cases last : d + BitVec.ofNat 64 (i + 1) = d + BitVec.ofNat 64 n
  · rw [ite_eq_left last, ite_eq_left last]
    rfl
  · rw [ite_eq_right last, ite_eq_right last]
    rfl

set_option maxRecDepth 65536 in
/-- The copy of the last push. -/
theorem inputCopy (site : InputSite p lib H r flags sig lock s witness m)
    (short : data.length ≤ sig.length)
    (at_ : InputPlaced p lib H cell r data m spent b c d u heap)
    (u15 : u 15 = d) (u19 : u 19 = b) (u20 : u 20 = BitVec.ofNat 64 data.length)
    (u23 : u 23 = b + BitVec.ofNat 64 data.length)
    (u22 : u 22 = BitVec.ofNat 64 (if data.length ≤ 28 then data.length else data.length + 29)) :
    Leads p lib ⟨coreRV64CountWitnessSigOpsBase + 396#64, u, heap⟩
      (Reached (coreRV64CountWitnessSigOpsBase + 424#64) fun q out =>
        InputPlaced p lib H cell r data m spent b c d q out ∧
          TempScript p H (r 2 - 136#64) data d out) := by
  obtain ⟨⟨u2, u8, u9, u18, u21, kept⟩, u10, saved, empty, held, place, off⟩ := at_
  have taken := site.taken
  have stack := site.stack
  have limit : data.length < 2 ^ 30 := (short.trans site.sigSmall).trans_lt (by decide)
  have code' := saved.code .countWitnessSigOps
  have emptyAt := fun _ : Unit => empty
  clear empty
  rv_run code' 408 424
  refine leads_pause (known := fun mid => Changes [(r 2 - 108#64, 4)] heap mid ∧
    readLE mid (r 2 - 108#64) 4 = BitVec.ofNat 64 (if data.length ≤ 28 then data.length
      else data.length + 29)) ⟨by region, ?_⟩ ?_
  · rv_fact
    exact size_field limit
  rintro mid ⟨stores, size⟩
  have part : Part (r 2 - 108#64, 4) (r 2 - 4416#64, 4416) := by region
  have mine := held.since.owned (a := r 2 - 4416#64) (n := 4416) taken
  have step := Since.changes (H := H) stores (by simpa using taken_part mine part)
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have saved := saved.copied still (changes_copy stores (by simpa using by region))
  have empty := vector_still (emptyAt ()) (changes_copy stores (by simpa using by region))
  have held := held.after step still taken (by region) (by simp)
    (by simpa using .inl ⟨part, by region⟩)
  have place := place.after step fun _ => by
    have := changes_copy stores (a := r 2 - 136#64) (n := 8) (by simpa using by region)
    rv_fact
  clear stores step still mine emptyAt
  have finish (q : Nat → Word) (out : Memory) (stores : Changes [(d, data.length)] mid out)
      (same : Spells d data out) (regs : InputRegs cell r q) (q10 : q 10 = r 2 - 136#64) :
      InputPlaced p lib H cell r data m spent b c d q out ∧
        TempScript p H (r 2 - 136#64) data d out := by
    have still := changes_frozen (p := p) stores (by simpa using place.own.write)
    have step := Since.changes (H := H) stores (by simpa using place.used held.since)
    have saved := saved.copied still (changes_copy stores (by
      simpa using place.off (by region) (by region)))
    have empty := vector_still empty (changes_copy stores (by
      simpa using place.off (by region) (by region)))
    have size : readLE out (r 2 - 108#64) 4 = readLE mid (r 2 - 108#64) 4 := by
      have := changes_copy stores (a := r 2 - 108#64) (n := 4)
        (by simpa using place.off (by region) (by region))
      rv_fact
    have place' := place.fill held.since stores
    have held := held.after step still taken (by region) (by simp) (by
      rw [List.forall_mem_singleton]
      exact place.part.imp (fun h => ⟨h, place.off (by region) (by region)⟩) fun h => ⟨h, off⟩)
    exact ⟨⟨regs, q10, saved, empty, held, place', off⟩, place'.script (by rv_fact) same⟩
  by_cases none : data = []
  · subst none
    rw [ite_eq_left (by simp)]
    exact reached (finish _ _ .refl (fun i lt => absurd lt (Nat.not_lt_zero i))
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact))
  have pos : 0 < data.length := List.length_pos_iff.mpr none
  rw [ite_eq_right (ends_apart pos (by omega))]
  have contents := held.vector.same
  have source : Shown p.readable 1 (b, data.length) := by
    have := shown_slice held.vector.own.toShown (o := 0) (k := data.length)
      (by have := held.vector.fit; omega)
    rwa [BitVec.add_zero] at this
  have away : Apart (d, data.length) (b, data.length) := off.mono_right (.head held.vector.fit)
  refine (leads_copyBytes pos (fun i w now lt still ready => inputByte (saved.code.frozen still)
    ready away lt) source contents away place.own place.wrap (by rv_fact) (by rv_fact)
    (by rv_fact)).mono ?_
  rintro ⟨pc, q, out⟩ ⟨at_, stores, same, all⟩
  dsimp only at at_ stores same all
  subst at_
  refine ⟨rfl, finish q out stores same ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_⟩
  all_goals try (refine (all _ (by decide)).trans ?_; rv_fact)
  refine fun k mem => (all k (by revert k; decide)).trans ?_
  revert k mem
  change Keeps [3, 4, 26, 27] _ r
  rv_keeps

end BtcLean.Impl.ISA.RV64.Chain
