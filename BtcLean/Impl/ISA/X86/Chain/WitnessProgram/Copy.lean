import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Ask
import BtcLean.Impl.ISA.X86.Chain.CopyIndex
import BtcLean.Impl.ISA.X86.Chain.WitnessProgram.Range

/-!
# The program that Core's witness program test returns on x86-64

After its tests, `CScript::IsWitnessProgram` copies the program into the vector
of the caller.

Checked claims:

* `programCopy`: the vector gets a new block with the program.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (ByteVector Since Spells add_sub_cancel_word changes_copy
  changes_frozen changes_parts offsets_ne part_slice program_rest room_fewer sext_word shown_slice
  taken_part unused_grant)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s : Word}
  {r u : Nat → Word} {f g : Flags} {bytes program : List UInt8} {v : Nat} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The function copies the program into a new block. -/
theorem programCopy (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : ProgramSite p H r bytes s m) (found : witnessProgram? bytes = some (v, program))
    (now : ProgramRange p H fs r bytes s m v u heap) :
    Leads p lib ⟨coreAMD64IsWitnessProgramBase + 229#64, u, g, heap, fs⟩
      (ProgramBack p H r f fs bytes m) := by
  obtain ⟨least, most, _, op, len, shape⟩ := program_rest found
  obtain ⟨u4, u5, u3, u12, df, kept, frame, old, script, value⟩ := now
  have ⟨link, _, stack, top, stackTaken, version, versionTaken, object, objectTaken, first, _,
    offVersion, offObject, offScript, offText, versionObject, versionScript, versionText, room⟩ :=
    site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have size : bytes.length = program.length + 2 := by rw [shape]; rfl
  have limit : program.length ≤ 40 := by omega
  have pos : 0 < program.length := by omega
  have all : Part (r 4 - 4184#64, 4184) (r 4 - 4184#64, 4192) := .head (by decide)
  have mine := taken_part stackTaken all
  have code' := frame.code .isWitnessProgram
  replace old := fun _ : Unit => old
  x_run code' 312 440
  have count : s + BitVec.ofNat 64 bytes.length - (s + 2#64) = BitVec.ofNat 64 program.length := by
    rw [size, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 program.length),
      ← BitVec.add_assoc, add_sub_cancel_word]
  rw [count, narrow_ofNat, toInt_small32 (by omega)]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  x_run code' 312 440
  rw [← narrow_ofNat, sext_word (by omega)]
  refine leads_branch (fun yes => absurd ((ofNat_same (b := 0) (by omega) (by decide)).mp yes)
    (by omega)) fun _ => ?_
  x_run code' 312 440
  refine leads_pause (known := fun mid => Changes [(r 4 - 80#64, 32)] heap mid ∧
    readLE mid (r 4 - 80#64) 8 = 8614092#64) ⟨by region, by x_fact⟩ ?_
  rintro mid ⟨stores, ret⟩
  have low : Part (r 4 - 80#64, 32) (r 4 - 4184#64, 4184) := by region
  have start := Since.changes (H := H) (old ()) (by simpa using ⟨versionTaken, mine⟩)
  have stackNow := start.owned mine
  have second := Since.changes (H := H) stores (by simpa using taken_part stackNow low)
  have still := changes_frozen (p := user p) stores (by simpa using by region)
  have frame := frame.copied host still (changes_copy stores (by simpa using by region))
  have script := script.after second
    (by simpa using (offScript.symm.mono_right (low.trans all)).symm)
    (by simpa using (offText.symm.mono_right (low.trans all)).symm)
  have value : readLE mid (r 6) 4 = BitVec.ofNat 64 v := by
    have := changes_copy stores (a := r 6) (n := 4)
      (by simpa using (offVersion.symm.mono_right (low.trans all)).symm)
    x_fact
  have since : Since H [] (programRanges r) 0 m mid := start.trans second (by simp) (by
    simpa using .inl (.inr low)) |>.parts (by simp [programRanges, Part.refl])
  have free : readLE mid (r 2) 8 = 0#64 := by
    have := changes_copy ((old ()).trans (changes_parts stores (by simpa using .inr low)))
      (a := r 2) (n := 24)
      (by simpa using ⟨versionObject, (offObject.symm.mono_right all).symm⟩)
    x_fact
  clear start second still stores
  have fewer := RV64.Chain.units_le pos
  have room' : ∃ k, H.room mid (k + units program.length) := by
    obtain ⟨k, all⟩ := room
    refine ⟨k, since.room _ (room_fewer (n := bytes.length - units program.length) ?_)⟩
    rwa [show k + units program.length + 0 + (bytes.length - units program.length) =
      k + bytes.length by omega]
  have fits : program.length ≤ largeLimit := limit.trans (by decide)
  have code := frame.code
  x_heap (leads_new (H := H) (n := program.length) cover) with q out same keeps grant
  rw [show r 4 + 18446744073709547440#64 = r 4 - 4176#64 by bv_omega] at grant
  obtain ⟨d, q0⟩ : ∃ d, q 0 = d := ⟨_, rfl⟩
  rw [q0] at grant
  have low : Part (r 4 - 4176#64, 4096) (r 4 - 4184#64, 4184) := by region
  have step := Since.grant grant
  have frame := frame.copied host same (step.copy (taken_part (since.owned stackTaken) (by region))
    (by simpa using by region))
  have script := script.after step
    (by simpa using (offScript.symm.mono_right (low.trans all)).symm)
    (by simpa using (offText.symm.mono_right (low.trans all)).symm)
  have value : readLE out (r 6) 4 = BitVec.ofNat 64 v := by
    have := step.copy (since.owned versionTaken)
      (by simpa using (offVersion.symm.mono_right (low.trans all)).symm)
    x_fact
  have free : readLE out (r 2) 8 = 0#64 := by
    have := step.copy (since.owned objectTaken)
      (by simpa using (offObject.symm.mono_right (low.trans all)).symm)
    x_fact
  have fresh := (unused_grant grant).since since
  have since := since.trans step (by simp) (by
    simpa using .inl ⟨r 4 - 4184#64, 4184, by simp [programRanges], low⟩)
  have code' := frame.code .isWitnessProgram
  x_run code' 312
  rw [ite_eq_right fun eq => offsets_ne (b := s) (o := 2) (q := bytes.length) (by omega)
    (by omega) eq]
  x_run code' 312
  have rest : s + (BitVec.ofNat 64 bytes.length + 18446744073709551614#64) - s =
      BitVec.ofNat 64 program.length := by
    rw [size, BitVec.ofNat_add, BitVec.add_assoc, add_sub_cancel_word]
    exact BitVec.add_zero _
  rw [rest]
  have own : Owned (reads p) (writes p) 1 (d, program.length) :=
    ⟨⟨Nat.mod_one _, ⟨grant.fits.le, fun i lt => (H.usable mid _ (grant.fresh i lt)).1⟩⟩,
      ⟨grant.fits.le, fun i lt => (H.usable mid _ (grant.fresh i lt)).2⟩⟩
  have source : Shown (reads p) 1 (s + 2#64, program.length) :=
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
  refine from_there (leads_moveLoop (kept := [3, 4, 5, 13, 14, 15])
    (v := put q 13 (d + BitVec.ofNat 64 program.length))
    (done := coreAMD64IsWitnessProgramBase + 330#64) (j := 2) (k := 1) (s := 14) (t := 0) pos
    (fun i u g heap lt same from_ to_ now => ?_) source contents away own grant.fits
    ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩) ?_
  · obtain ⟨u2, u1, u14, u0, df, same_⟩ := now
    have code' := (frame.code.frozen same) .isWitnessProgram
    x_run code' 330 312
    rw [show s + (BitVec.ofNat 64 i + 2#64) = s + 2#64 + BitVec.ofNat 64 i by
      rw [BitVec.add_assoc, BitVec.add_comm (2#64)]]
    refine copied_byte lt (by omega) (by rfl) (by region) (by x_fact; exact clip_byte _ _)
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [↓readPut]
      exact (BitVec.ofNat_add ..).symm
    iterate 4 x_fact
    · x_keeps
  rintro w g fin ⟨stores, same, now⟩
  obtain ⟨w2, w1, w14, w0, df, rest⟩ := now
  have live := grant.live
  have still := changes_frozen (p := user p) stores (by simpa using own.write)
  have fill := Since.changes (H := H) stores (by simpa using Heap.block_owned live)
  have frame := frame.copied host still (changes_copy stores (by
    simpa using (fresh.apart (a := r 4 - 4184#64) (n := 4192) stackTaken).mono_right (by region)))
  have value : readLE fin (r 6) 4 = BitVec.ofNat 64 v := by
    have := changes_copy stores (a := r 6) (n := 4) (by simpa using fresh.apart versionTaken)
    x_fact
  have free : readLE fin (r 2) 8 = 0#64 := by
    have := changes_copy stores (a := r 2) (n := 24) (by simpa using fresh.apart objectTaken)
    x_fact
  have since := since.trans fill (by simp) (by simpa using .inr fresh)
  have live := fill.blocks _ _ pos grant.nonzero live (by simp)
  clear stores still fill step
  have code' := frame.code .isWitnessProgram
  x_run code' 106 366
  refine leads_pause (known := fun done => Changes [(r 2, 24)] fin done ∧
    readLE done (r 2) 8 = d ∧ readLE done (r 2 + 8#64) 8 = d + BitVec.ofNat 64 program.length ∧
    readLE done (r 2 + 16#64) 8 = d + BitVec.ofNat 64 program.length)
    ⟨by region, by x_fact, by x_fact, by x_fact⟩ ?_
  rintro done ⟨stores, one, two, three⟩
  have last := Since.changes (H := H) stores (by simpa using since.owned objectTaken)
  have still := changes_frozen (p := user p) stores (by simpa using object.write)
  have frame := frame.copied host still (changes_copy stores (by
    simpa using (offObject.symm.mono_right (by region : Part (r 4 - 48#64, 56) _))))
  have value : readLE done (r 6) 4 = BitVec.ofNat 64 v := by
    have := changes_copy stores (a := r 6) (n := 4) (by simpa using versionObject.symm)
    x_fact
  have block := changes_copy stores (a := d) (n := program.length)
    (by simpa using (fresh.apart objectTaken).symm)
  have since := since.trans last (by simp) (by simp [programRanges, Part.refl])
  have live := last.blocks _ _ pos grant.nonzero live (by simp)
  have vector : ByteVector (user p) H (r 2) program d program.length done :=
    ⟨one, two, three, Nat.le_refl _, fits, grant.fits, own, .inr ⟨pos, grant.nonzero, live⟩,
      same.copied block⟩
  clear stores still last block
  have code' := frame.code .isWitnessProgram
  x_run code' 106
  exact programEnd host site frame since.keeps (by x_fact) (by x_fact) (by x_keeps)
    (.inr ⟨v, program, d, program.length, found, by x_fact, value, vector, fresh,
      since.less (by omega)⟩)

end BtcLean.Impl.ISA.X86.Chain
