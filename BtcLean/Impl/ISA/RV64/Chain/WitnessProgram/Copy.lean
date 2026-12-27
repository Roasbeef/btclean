import BtcLean.Impl.ISA.RV64.Chain.CopyBytes
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Ask
import BtcLean.Impl.ISA.RV64.Chain.WitnessProgram.Test

/-!
# The program that Core's witness program test returns

After its tests, `CScript::IsWitnessProgram` stores the version and copies the
program into the vector of the caller.

Checked claims:

* `programRange`: the function stores the version and has the range of the
  program.
* `programCopy`: the vector gets a new block with the program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {cell s : Word} {bytes program : List UInt8} {v : Nat} {m mid heap : Memory}

set_option maxRecDepth 65536 in
/-- The function stores the version and finds the bytes of the program. -/
theorem programRange (site : ProgramSite p H r bytes s m) (small : v < 17)
    (size : 4 ≤ bytes.length ∧ bytes.length ≤ 42) {t : State}
    (now : ProgramFound p lib H cell r bytes s m v t) :
    Leads p lib t (Reached (coreRV64IsWitnessProgramBase + 216#64) fun u heap =>
      u 2 = r 2 - 96#64 ∧ u 8 = cell ∧ u 9 = r 12 ∧ u 18 = s + 2#64 ∧
      u 21 = s + BitVec.ofNat 64 bytes.length ∧ Keeps [3, 4, 22, 23, 24, 25, 26, 27] u r ∧
      ProgramSaved p lib cell r heap ∧ Changes [(r 11, 4), (r 2 - 4192#64, 4192)] m heap ∧
      HeldScript p H (r 10) bytes s heap ∧ readLE heap (r 11) 4 = BitVec.ofNat 64 v) := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨at_, u2, u8, u9, u11, u13, u15, kept, saved, old, script⟩ := now
  dsimp only at at_ u2 u8 u9 u11 u13 u15 kept saved old script
  subst at_
  obtain ⟨link, stack, stackTaken, version, versionTaken, object, objectTaken, first, _,
    offVersion, offObject, offScript, offText, versionObject, versionScript, versionText, room⟩ :=
    id site
  have code' := saved.code .isWitnessProgram
  replace old := fun _ : Unit => old
  obtain ⟨place, placeTaken, text, textTaken, few, wrap, at_, same⟩ := id script
  have finish {q : Nat → Word} {mid : Memory} (stores : Changes [(r 11, 4)] heap mid)
      (value : readLE mid (r 11) 4 = BitVec.ofNat 64 v) (q2 : q 2 = r 2 - 96#64) (q8 : q 8 = cell)
      (q9 : q 9 = r 12) (q18 : q 18 = s + 2#64) (q21 : q 21 = s + BitVec.ofNat 64 bytes.length)
      (others : Keeps [3, 4, 22, 23, 24, 25, 26, 27] q r) :
      Leads p lib ⟨coreRV64IsWitnessProgramBase + 216#64, q, mid⟩ (Reached
        (coreRV64IsWitnessProgramBase + 216#64) fun u heap =>
          u 2 = r 2 - 96#64 ∧ u 8 = cell ∧ u 9 = r 12 ∧ u 18 = s + 2#64 ∧
          u 21 = s + BitVec.ofNat 64 bytes.length ∧ Keeps [3, 4, 22, 23, 24, 25, 26, 27] u r ∧
          ProgramSaved p lib cell r heap ∧ Changes [(r 11, 4), (r 2 - 4192#64, 4192)] m heap ∧
          HeldScript p H (r 10) bytes s heap ∧ readLE heap (r 11) 4 = BitVec.ofNat 64 v) := by
    have taken : H.Owned heap (r 11) 4 := (Since.changes (H := H) (old ())
      (by simpa using stackTaken)).owned versionTaken
    have part : Part (r 2 - 72#64, 72) (r 2 - 4192#64, 4192) := by region
    exact reached ⟨q2, q8, q9, q18, q21, others,
      saved.copied (changes_frozen stores (by simpa using version.write))
        (changes_copy stores (by simpa using (offVersion.symm.mono_right part))),
      (changes_parts (old ()) (by simp [Part.refl])).trans
        (changes_parts stores (by simp [Part.refl])),
      script.after (Since.changes stores (by simpa using taken)) (by simpa using versionScript)
        (by simpa using versionText), value⟩
  rcases at_ with ⟨size, le, rfl⟩ | ⟨size, start⟩
  · rv_run code' 204 216 326
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    rv_run code' 216
    rw [up_down (by omega)]
    refine finish ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · region
    · rv_fact
      rw [BitVec.ushiftRight_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    all_goals first | rv_keeps | rv_fact
  · rv_run code' 204 216 326
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    rv_run code' 216
    rw [size_word (by omega)]
    refine finish ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · region
    · rv_fact
      rw [BitVec.ushiftRight_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    all_goals first | rv_keeps | rv_fact

set_option maxRecDepth 65536 in
/-- One round of the copy. -/
theorem programByte {d src : Word} {i n : Nat} (code : Linked p CoreConnectRV64.image heap)
    (ready : CopyReady p d src n i u) (off : Apart (d, n) (src, n)) (lt : i < n) :
    Leads p lib ⟨coreRV64IsWitnessProgramBase + 264#64, u, heap⟩
      (CopyRound d src (coreRV64IsWitnessProgramBase + 264#64)
        (coreRV64IsWitnessProgramBase + 280#64) n i u heap) := by
  obtain ⟨from_, to_, u14, u15, u12⟩ := ready
  have code' := code .isWitnessProgram
  have gap : Apart (d + BitVec.ofNat 64 i, 1) (src + BitVec.ofNat 64 i, 1) :=
    ((off.mono_right (part_slice (by omega))).symm.mono_right (part_slice (by omega))).symm
  have step (a : Word) : a + (BitVec.ofNat 64 i + 1#64) = a + BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.ofNat_add]
  rv_run code' 264 280
  rw [step, step]
  refine .done ⟨?_, by dsimp only; region, by dsimp only; rv_fact; exact clip_byte _ _,
    by dsimp only; rv_fact, by dsimp only; rv_fact, by dsimp only [copyKept]; rv_keeps⟩
  by_cases last : d + BitVec.ofNat 64 n = d + BitVec.ofNat 64 (i + 1)
  · rw [ite_eq_left last, ite_eq_left last.symm]
    rfl
  · rw [ite_eq_right last, ite_eq_right (Ne.symm last)]
    rfl

set_option maxRecDepth 65536 in
/-- The function copies the program into a new block. -/
theorem programCopy (cover : lib.Covers (heapLibrary H)) (site : ProgramSite p H r bytes s m)
    (found : witnessProgram? bytes = some (v, program)) (u2 : u 2 = r 2 - 96#64) (u8 : u 8 = cell)
    (u9 : u 9 = r 12) (u18 : u 18 = s + 2#64) (u21 : u 21 = s + BitVec.ofNat 64 bytes.length)
    (kept : Keeps [3, 4, 22, 23, 24, 25, 26, 27] u r) (saved : ProgramSaved p lib cell r heap)
    (old : Changes [(r 11, 4), (r 2 - 4192#64, 4192)] m heap)
    (script : HeldScript p H (r 10) bytes s heap)
    (value : readLE heap (r 11) 4 = BitVec.ofNat 64 v) :
    Leads p lib ⟨coreRV64IsWitnessProgramBase + 216#64, u, heap⟩ (ProgramBack p H r bytes m) := by
  obtain ⟨low, high, _, op, len, shape⟩ := program_rest found
  obtain ⟨link, stack, stackTaken, version, versionTaken, object, objectTaken, first, _,
    offVersion, offObject, offScript, offText, versionObject, versionScript, versionText, room⟩ :=
    id site
  have size : bytes.length = program.length + 2 := by rw [shape]; rfl
  have limit : program.length ≤ 40 := by omega
  have pos : 0 < program.length := by omega
  have code' := saved.code .isWitnessProgram
  replace old := fun _ : Unit => old
  rv_run code' 340 344 250
  rw [show s + BitVec.ofNat 64 bytes.length - (s + 2#64) = BitVec.ofNat 64 program.length by
    rw [size, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 program.length), ←
      BitVec.add_assoc, add_sub_cancel_word], sext_word (by omega), toInt_small (by omega)]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  rv_run code' 340 344 250
  refine leads_branch (fun yes => absurd (ofNat_zero (by omega) yes) (by omega)) fun _ => ?_
  rv_run code' 340 344 250
  refine leads_pause (known := fun mid => Changes [(r 2 - 96#64, 24)] heap mid) (by region) ?_
  intro mid stores
  have low : Part (r 2 - 96#64, 24) (r 2 - 4192#64, 4192) := by region
  have start := Since.changes (H := H) (old ()) (by
    simpa using ⟨versionTaken, stackTaken⟩)
  have stackNow := start.owned stackTaken
  have second := Since.changes (H := H) stores (by simpa using taken_part stackNow low)
  have still := changes_frozen (p := p) stores (by simpa using by region)
  have saved := saved.copied still (changes_copy stores (by simpa using by region))
  have script := script.after second (by simpa using (offScript.symm.mono_right low).symm)
    (by simpa using (offText.symm.mono_right low).symm)
  have value : readLE mid (r 11) 4 = BitVec.ofNat 64 v := by
    have := changes_copy stores (a := r 11) (n := 4)
      (by simpa using (offVersion.symm.mono_right low).symm)
    rv_fact
  have since : Since H [] (programRanges r) 0 m mid := start.trans second (by simp) (by
    simpa using .inl (.inr low)) |>.parts (by simp [programRanges, Part.refl])
  have free : readLE mid (r 12) 8 = 0#64 := by
    have := changes_copy ((old ()).trans (changes_parts stores (by simpa using .inr low)))
      (a := r 12) (n := 24) (by simpa using ⟨versionObject, offObject⟩)
    rv_fact
  clear start second still stores
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have room' : ∃ k, H.room mid (k + units program.length) := by
    obtain ⟨k, all⟩ := room
    refine ⟨k, since.room _ (room_fewer (n := bytes.length - units program.length) ?_)⟩
    have := units_le pos
    rwa [show k + units program.length + 0 + (bytes.length - units program.length) =
      k + bytes.length by omega]
  have fits : program.length ≤ largeLimit := limit.trans (by decide)
  rv_heap (leads_new (n := program.length) cover) with q out same keeps _
  have grant : H.Grant [(r 2 - 96#64 - 4096#64, 4096)] mid out program.length (q 10) := by
    assumption
  rw [show r 2 - 96#64 - 4096#64 = r 2 - 4192#64 by rw [BitVec.sub_sub]; rfl] at grant
  obtain ⟨d, q10⟩ : ∃ d, q 10 = d := ⟨_, rfl⟩
  rw [q10] at grant
  have low : Part (r 2 - 4192#64, 4096) (r 2 - 4192#64, 4192) := by region
  have step := Since.grant grant
  have saved := saved.copied (by assumption) (step.copy (taken_part (since.owned stackTaken)
    (by region)) (by simpa using by region))
  have script := script.after step (by simpa using (offScript.symm.mono_right low).symm)
    (by simpa using (offText.symm.mono_right low).symm)
  have value : readLE out (r 11) 4 = BitVec.ofNat 64 v := by
    have := step.copy (since.owned versionTaken) (by
      simpa using (offVersion.symm.mono_right low).symm)
    rv_fact
  have free : readLE out (r 12) 8 = 0#64 := by
    have := step.copy (since.owned objectTaken) (by
      simpa using (offObject.symm.mono_right low).symm)
    rv_fact
  have fresh := (unused_grant grant).since since
  have since := since.trans step (by simp) (by
    simpa using .inl ⟨r 2 - 4192#64, 4192, by simp [programRanges], low⟩)
  have code' := saved.code .isWitnessProgram
  rv_run code' 264
  rw [ite_eq_right (fun eq => offsets_ne (b := s) (o := 2) (q := bytes.length) (by omega) (by omega)
    eq.symm)]
  rv_run code' 264
  have own : Owned p.readable p.writable 1 (d, program.length) :=
    ⟨⟨Nat.mod_one _, ⟨grant.fits.le, fun i lt => (H.usable mid _ (grant.fresh i lt)).1⟩⟩,
      ⟨grant.fits.le, fun i lt => (H.usable mid _ (grant.fresh i lt)).2⟩⟩
  have source : Shown p.readable 1 (s + 2#64, program.length) :=
    shown_slice (o := 2) script.text (by omega)
  have contents : Spells (s + 2#64) program out := by
    intro i lt
    have := script.same (i + 2) (by omega)
    subst shape
    rw [List.getElem_cons_succ, List.getElem_cons_succ] at this
    rw [← this, word, word, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i),
      ← BitVec.add_assoc]
  have away : Apart (d, program.length) (s + 2#64, program.length) :=
    (fresh.apart (a := s) (n := bytes.length) site.script.textTaken).mono_right
      (part_slice (o := 2) (by omega))
  refine (leads_copyBytes pos (fun i w now lt still ready => programByte (saved.code.frozen still)
    ready away lt) source contents away own grant.fits ?_ ?_ ?_).bind ?_
  · rv_fact
  · rv_fact
  · rv_fact
  rintro ⟨pc, w, fin⟩ ⟨at_, stores, same, all⟩
  dsimp only at at_ stores same all
  subst at_
  have live := grant.live
  have still := changes_frozen (p := p) stores (by simpa using own.write)
  have fill := Since.changes (H := H) stores (by simpa using Heap.block_owned live)
  have saved := saved.copied still (changes_copy stores (by
    simpa using (fresh.apart (a := r 2 - 4192#64) (n := 4192) stackTaken).mono_right (by region)))
  have value : readLE fin (r 11) 4 = BitVec.ofNat 64 v := by
    have := changes_copy stores (a := r 11) (n := 4) (by simpa using fresh.apart versionTaken)
    rv_fact
  have free : readLE fin (r 12) 8 = 0#64 := by
    have := changes_copy stores (a := r 12) (n := 24) (by simpa using fresh.apart objectTaken)
    rv_fact
  have since := since.trans fill (by simp) (by simpa using .inr fresh)
  have live := fill.blocks _ _ pos grant.nonzero live (by simp)
  clear stores still fill step
  have w2 := (all 2 (by decide)).trans (show _ = r 2 - 96#64 by rv_fact)
  have w8 := (all 8 (by decide)).trans (show _ = cell by rv_fact)
  have w9 := (all 9 (by decide)).trans (show _ = r 12 by rv_fact)
  have w12 := (all 12 (by decide)).trans (show _ = d + BitVec.ofNat 64 program.length by rv_fact)
  have w16 := (all 16 (by decide)).trans (show _ = d by rv_fact)
  have w20 := (all 20 (by decide)).trans (show _ = d + BitVec.ofNat 64 program.length by
    rv_fact
    exact BitVec.add_comm _ _)
  have others : Keeps [3, 4, 22, 23, 24, 25, 26, 27] w r := by
    refine fun k mem => (all k (by revert k; decide)).trans ?_
    revert k mem
    change Keeps [3, 4, 22, 23, 24, 25, 26, 27] _ r
    rv_keeps
  clear all
  have code' := saved.code .isWitnessProgram
  rv_run code' 104 306
  refine leads_pause (known := fun done => Changes [(r 12, 24)] fin done ∧
    readLE done (r 12) 8 = d ∧ readLE done (r 12 + 8#64) 8 = d + BitVec.ofNat 64 program.length ∧
    readLE done (r 12 + 16#64) 8 = d + BitVec.ofNat 64 program.length)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro done ⟨stores, one, two, three⟩
  have last := Since.changes (H := H) stores (by simpa using since.owned objectTaken)
  have still := changes_frozen (p := p) stores (by simpa using object.write)
  have saved := saved.copied still (changes_copy stores (by
    simpa using (offObject.symm.mono_right (by region : Part (r 2 - 72#64, 72) _))))
  have value : readLE done (r 11) 4 = BitVec.ofNat 64 v := by
    have := changes_copy stores (a := r 11) (n := 4) (by simpa using versionObject.symm)
    rv_fact
  have block := changes_copy stores (a := d) (n := program.length)
    (by simpa using (fresh.apart objectTaken).symm)
  have since := since.trans last (by simp) (by simp [programRanges, Part.refl])
  have live := last.blocks _ _ pos grant.nonzero live (by simp)
  have vector : ByteVector p H (r 12) program d program.length done :=
    ⟨one, two, three, Nat.le_refl _, fits, grant.fits, own, .inr ⟨pos, grant.nonzero, live⟩,
      same.copied block⟩
  clear stores still last block
  have code' := saved.code .isWitnessProgram
  rv_run code' 104
  refine programEnd site saved since.keeps (by rv_fact) (by rv_fact) (by rv_keeps)
    (.inr ⟨v, program, d, program.length, found, by rv_fact, value, vector, fresh, since.less ?_⟩)
  have := units_le pos
  omega

end BtcLean.Impl.ISA.RV64.Chain
