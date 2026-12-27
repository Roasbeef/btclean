import BtcLean.Impl.ISA.RV64.Chain.HeldVector
import BtcLean.Impl.ISA.RV64.Chain.WitnessProgram.Saved
import BtcLean.Impl.ISA.RV64.Chain.WitnessProgram.Site
import BtcLean.Impl.ISA.RV64.Chain.WitnessProgram.Words

/-!
# The tests of Core's witness program test

`CScript::IsWitnessProgram` looks at the size of the script and at its first
two bytes.

Checked claims:

* `programTest`: the function returns false if the script is not a witness
  program. Otherwise it has the version of the program.
* `programEnd`: the end of the function gives its result to the caller.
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

/-- The ranges that the function may change. -/
def programRanges (r : Nat → Word) : List (Word × Nat) :=
  [(r 11, 4), (r 12, 24), (r 2 - 4192#64, 4192)]

/-- What the function returns. -/
def ProgramBack (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (bytes : List UInt8)
    (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64IsWitnessProgramBase, r, m⟩ (programRanges r) fun q heap =>
    (witnessProgram? bytes = none ∧ q 10 = 0#64 ∧ Changes [(r 2 - 4192#64, 4192)] m heap) ∨
      ∃ v program b c, witnessProgram? bytes = some (v, program) ∧ q 10 = 1#64 ∧
        readLE heap (r 11) 4 = BitVec.ofNat 64 v ∧ ByteVector p H (r 12) program b c heap ∧
          Unused H m (b, c) ∧ Since H [] (programRanges r) bytes.length m heap

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem programEnd (site : ProgramSite p H r bytes s m) (saved : ProgramSaved p lib cell r heap)
    (keeps : H.Keeps (programRanges r) m heap) (u2 : u 2 = r 2 - 96#64) (u8 : u 8 = cell)
    (kept : Keeps [3, 4, 22, 23, 24, 25, 26, 27] u r)
    (done : (witnessProgram? bytes = none ∧ u 10 = 0#64 ∧
      Changes [(r 2 - 4192#64, 4192)] m heap) ∨
      ∃ v program b c, witnessProgram? bytes = some (v, program) ∧ u 10 = 1#64 ∧
        readLE heap (r 11) 4 = BitVec.ofNat 64 v ∧ ByteVector p H (r 12) program b c heap ∧
          Unused H m (b, c) ∧ Since H [] (programRanges r) bytes.length m heap) :
    Leads p lib ⟨coreRV64IsWitnessProgramBase + 104#64, u, heap⟩
      (ProgramBack p H r bytes m) := by
  have link := site.link
  have stack := site.stack
  have code' := saved.code .isWitnessProgram
  obtain ⟨host, _, s1, s8, s9, s18, s19, s20, s21, sg⟩ := id saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  rv_run code'
  rv_run code'
  refine handed_back link rfl ?_ ?_ keeps ?_
  · rv_fact
  · rv_keeps
  · simpa only [↓readPut] using done

/-- The function has found the version `v`. -/
def ProgramFound (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (bytes : List UInt8) (s : Word) (m : Memory) (v : Nat) : State → Prop :=
  Reached (coreRV64IsWitnessProgramBase + 194#64) fun u heap => u 2 = r 2 - 96#64 ∧
    u 8 = cell ∧ u 9 = r 12 ∧ u 11 = r 11 ∧ u 13 = BitVec.ofNat 64 v ∧ u 15 = r 10 ∧
    Keeps [3, 4, 22, 23, 24, 25, 26, 27] u r ∧ ProgramSaved p lib cell r heap ∧
    Changes [(r 2 - 4192#64, 4192)] m heap ∧ HeldScript p H (r 10) bytes s heap

set_option maxRecDepth 65536 in
/-- The tests of the size and of the first two bytes. -/
theorem programTest (host : Host p lib cell m) (code : Linked p CoreConnectRV64.image m)
    (site : ProgramSite p H r bytes s m) :
    Leads p lib ⟨coreRV64IsWitnessProgramBase, r, m⟩ fun t => ProgramBack p H r bytes m t ∨
      ∃ v program, witnessProgram? bytes = some (v, program) ∧
        ProgramFound p lib H cell r bytes s m v t := by
  obtain ⟨link, stack, stackTaken, version, versionTaken, object, objectTaken, first, script,
    offVersion, offObject, offScript, offText, versionObject, versionScript, versionText, room⟩ :=
    id site
  obtain ⟨place, placeTaken, text, textTaken, small, wrap, at_, same⟩ := id script
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have code' := code .isWitnessProgram
  -- The state after the prologue.
  have enter (mid : Memory) (old : Changes [(r 2 - 96#64, 96)] m mid) :
      Changes [(r 2 - 4192#64, 4192)] m mid ∧ HeldScript p H (r 10) bytes s mid := by
    have part : Part (r 2 - 96#64, 96) (r 2 - 4192#64, 4192) := by region
    have old := changes_parts (qs := [(r 2 - 4192#64, 4192)]) old (by simpa using part)
    exact ⟨old, script.after (Since.changes old (by simpa using stackTaken))
      (by simpa using offScript) (by simpa using offText)⟩
  have back {q : Nat → Word} {mid : Memory} (saved : ProgramSaved p lib cell r mid)
      (old : Changes [(r 2 - 4192#64, 4192)] m mid) (none : witnessProgram? bytes = none)
      (q2 : q 2 = r 2 - 96#64) (q8 : q 8 = cell) (q10 : q 10 = 0#64)
      (kept : Keeps [3, 4, 22, 23, 24, 25, 26, 27] q r) :
      Leads p lib ⟨coreRV64IsWitnessProgramBase + 104#64, q, mid⟩ fun t =>
        ProgramBack p H r bytes m t ∨ ∃ v program, witnessProgram? bytes = some (v, program) ∧
          ProgramFound p lib H cell r bytes s m v t :=
    .mono (programEnd site saved (Since.changes (H := H) old (by simpa using stackTaken)
      |>.keeps.parts (by simp [programRanges, Part.refl])) q2 q8 kept (.inl ⟨none, q10, old⟩)) fun _
        => .inl
  rcases at_ with ⟨size, le, rfl⟩ | ⟨size, start⟩
  · rv_run code'
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    refine leads_pause (known := fun mid => Changes [(r 2 - 96#64, 96)] m mid ∧
      ProgramSaved p lib cell r mid) ⟨by region, ?_⟩ ?_
    · constructor <;> rv_fact
    rintro mid ⟨stores, saved⟩
    obtain ⟨old, script⟩ := enter mid stores
    clear stores enter code
    replace old := fun _ : Unit => old
    have code' := saved.code .isWitnessProgram
    rv_run code' 102 104 178 194
    rw [toNat_small (by omega)]
    refine leads_branch (fun few => ?_) fun more => ?_
    · rv_run code' 104
      exact back saved (old ()) (program_size (by omega)) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_keeps)
    obtain ⟨op, len, rest, rfl⟩ := program_shape (bytes := bytes) (by omega)
    have zero := script.byte (i := 0) (by simp)
    have one := script.byte (i := 1) (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at zero one
    have two : Shown p.readable 1 (r 10, 2) := by
      have := shown_slice (o := 0) (k := 2) text (by simp)
      rwa [BitVec.add_zero] at this
    by_cases op0 : op = 0
    · subst op0
      rv_run code' 102 104 178 194
      rv_run code' 102 104 194
      rw [up_down (by omega), program_length]
      refine leads_branch (fun yes => ?_) fun no => ?_
      · have yes := ofNat_same (by omega) (by have := len.toNat_lt; omega) yes
        rv_run code' 102 104 194
        refine .done (.inr ⟨0, rest, ?_, rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_fact, by dsimp only; rv_keeps, saved, old (), script⟩)
        rw [program_zero (by omega) (by omega), ite_eq_left yes.symm]
      · rv_run code' 104
        refine back saved (old ()) ?_ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
        rw [program_zero (by omega) (by omega), ite_eq_right fun eq => no (by rw [eq])]
    · have byte := op.toNat_lt
      rv_run code' 102 104 178 194
      refine leads_branch (fun zero => absurd zero fun eq => op0 ?_) fun _ => ?_
      · exact UInt8.toNat_inj.mp (ofNat_same (by omega) (by decide) eq)
      rv_run code' 102 104 194
      refine leads_branch (fun far => ?_) fun near => ?_
      · refine back saved (old ()) ?_ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
        rw [program_other op0 (by omega) (by omega), ite_eq_right fun h =>
          Nat.not_le.mpr far ((opcode_distance byte).mpr h.1)]
      obtain ⟨low, high⟩ := (opcode_distance byte).mp (Nat.not_lt.mp near)
      rv_run code' 102 104 194
      rw [up_down (by omega), program_length]
      refine leads_branch (fun yes => ?_) fun no => ?_
      · have yes := ofNat_same (by omega) (by have := len.toNat_lt; omega) yes
        rv_run code' 102 104 194
        rw [opcode_number low high]
        refine .done (.inr ⟨op.toNat - 0x50, rest, ?_, rfl, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps, saved, old (), script⟩)
        rw [program_other op0 (by omega) (by omega), ite_eq_left ⟨⟨low, high⟩, yes.symm⟩]
      · refine back saved (old ()) ?_ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
        rw [program_other op0 (by omega) (by omega), ite_eq_right fun h => no (by rw [h.2])]
  · rv_run code'
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    refine leads_pause (known := fun mid => Changes [(r 2 - 96#64, 96)] m mid ∧
      ProgramSaved p lib cell r mid) ⟨by region, ?_⟩ ?_
    · constructor <;> rv_fact
    rintro mid ⟨stores, saved⟩
    obtain ⟨old, script⟩ := enter mid stores
    have startNow : readLE mid (r 10) 8 = s := by
      have := changes_copy old (a := r 10) (n := 32) (by simpa using offScript)
      rv_fact
    clear stores enter code
    replace old := fun _ : Unit => old
    have code' := saved.code .isWitnessProgram
    rv_run code' 102 104 192 194 310
    refine leads_branch (fun yes => ?_) fun no => ?_
    swap
    · rv_run code' 104
      exact back saved (old ()) (program_size fun h => no ((program_field small).mpr h))
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    obtain ⟨least, most⟩ := (program_field small).mp yes
    obtain ⟨op, len, rest, rfl⟩ := program_shape (bytes := bytes) (by omega)
    have zero := script.byte (i := 0) (by simp)
    have one := script.byte (i := 1) (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at zero one
    have two : Shown p.readable 1 (s, 2) := by
      have := shown_slice (o := 0) (k := 2) text (by simp)
      rwa [BitVec.add_zero] at this
    by_cases op0 : op = 0
    · subst op0
      rv_run code' 102 104 192 194 310
      rv_run code' 102 104 192 194 310
      rw [size_word (by omega), up_down (by omega), program_length]
      refine leads_branch (fun yes => ?_) fun no => ?_
      · have yes := ofNat_same (by omega) (by have := len.toNat_lt; omega) yes
        rv_run code' 102 104 194
        refine .done (.inr ⟨0, rest, ?_, rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_fact, by dsimp only; rv_keeps, saved, old (), script⟩)
        rw [program_zero (by omega) (by omega), ite_eq_left yes.symm]
      · rv_run code' 104
        refine back saved (old ()) ?_ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
        rw [program_zero (by omega) (by omega), ite_eq_right fun eq => no (by rw [eq])]
    · have byte := op.toNat_lt
      rv_run code' 102 104 192 194 310
      refine leads_branch (fun zero => absurd zero fun eq => op0 ?_) fun _ => ?_
      · exact UInt8.toNat_inj.mp (ofNat_same (by omega) (by decide) eq)
      rv_run code' 102 104 194
      refine leads_branch (fun far => ?_) fun near => ?_
      · refine back saved (old ()) ?_ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
        rw [program_other op0 (by omega) (by omega), ite_eq_right fun h =>
          Nat.not_le.mpr far ((opcode_distance byte).mpr h.1)]
      obtain ⟨low, high⟩ := (opcode_distance byte).mp (Nat.not_lt.mp near)
      rv_run code' 102 104 194
      rw [size_word (by omega), up_down (by omega), program_length]
      refine leads_branch (fun yes => ?_) fun no => ?_
      · have yes := ofNat_same (by have := len.toNat_lt; omega) (by omega) yes
        rv_run code' 102 104 194
        rw [opcode_number low high]
        refine .done (.inr ⟨op.toNat - 0x50, rest, ?_, rfl, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps, saved, old (), script⟩)
        rw [program_other op0 (by omega) (by omega), ite_eq_left ⟨⟨low, high⟩, yes⟩]
      · refine back saved (old ()) ?_ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
        rw [program_other op0 (by omega) (by omega), ite_eq_right fun h => no (by rw [h.2])]

end BtcLean.Impl.ISA.RV64.Chain
