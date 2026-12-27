import BtcLean.Impl.ISA.RV64.Chain.ByteVector
import BtcLean.Impl.ISA.RV64.Chain.WitnessProgram.Words
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.SizeWords
import BtcLean.Impl.ISA.X86.Chain.WitnessProgram.Frame
import BtcLean.Impl.ISA.X86.Chain.WitnessProgram.Site
import BtcLean.Impl.ISA.X86.Chain.WitnessProgram.Words

/-!
# The tests of Core's witness program test on x86-64

`CScript::IsWitnessProgram` looks at the size of the script and at its first
two bytes.

Checked claims:

* `programTest`: the function returns false if the script is not a witness
  program. Otherwise it has the version of the program.
* `programEnd`: the end of the function gives its result to the caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (ByteVector HeldScript Since Unused changes_copy changes_parts
  shown_slice  program_field program_other program_shape program_size program_zero taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s : Word}
  {r u : Nat → Word} {f g : Flags} {bytes : List UInt8} {m heap : Memory}

/-- The ranges that the function may change. -/
def programRanges (r : Nat → Word) : List (Word × Nat) :=
  [(r 6, 4), (r 2, 24), (r 4 - 4184#64, 4184)]

/-- What the function returns. -/
def ProgramBack (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word) (f : Flags) (fs : Word)
    (bytes : List UInt8) (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64IsWitnessProgramBase, r, f, m, fs⟩ (programRanges r) fun q heap =>
    (witnessProgram? bytes = none ∧ q 0 = 0#64 ∧ Changes [(r 4 - 4184#64, 4184)] m heap) ∨
      ∃ v program b c, witnessProgram? bytes = some (v, program) ∧ q 0 = 1#64 ∧
        readLE heap (r 6) 4 = BitVec.ofNat 64 v ∧ ByteVector (user p) H (r 2) program b c heap ∧
          Unused H m (b, c) ∧ Since H [] (programRanges r) bytes.length m heap

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem programEnd (host : Host p lib fs) (site : ProgramSite p H r bytes s m)
    (frame : ProgramFrame p fs r m heap) (keeps : H.Keeps (programRanges r) m heap)
    (u4 : u 4 = r 4 - 72#64) (df : Forward u) (kept : Keeps [15] u r)
    (done : (witnessProgram? bytes = none ∧ u 1 = 0#64 ∧
      Changes [(r 4 - 4184#64, 4184)] m heap) ∨
      ∃ v program b c, witnessProgram? bytes = some (v, program) ∧ u 1 = 1#64 ∧
        readLE heap (r 6) 4 = BitVec.ofNat 64 v ∧ ByteVector (user p) H (r 2) program b c heap ∧
          Unused H m (b, c) ∧ Since H [] (programRanges r) bytes.length m heap) :
    Leads p lib ⟨coreAMD64IsWitnessProgramBase + 106#64, u, g, heap, fs⟩
      (ProgramBack p H r f fs bytes m) := by
  have link := site.link
  have stack := site.stack
  have top := site.top
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, back, s14, s13, s12, s5, s3, sg⟩ := frame
  have code' := code .isWitnessProgram
  x_run code'
  x_run code'
  refine handed_back (by x_fact) (by x_fact) (by x_fact) (by x_fact) keeps ?_
  rcases done with ⟨none, u1, changes⟩ | ⟨v, program, b, c, found, u1, rest⟩
  · exact .inl ⟨none, by x_fact; rfl, changes⟩
  · exact .inr ⟨v, program, b, c, found, by x_fact; rfl, rest⟩

/-- The function has found the version `v`. -/
def ProgramFound (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (bytes : List UInt8) (s : Word) (m : Memory) (v : Nat) : State → Prop :=
  Reached (coreAMD64IsWitnessProgramBase + 207#64) fs fun u heap => u 4 = r 4 - 72#64 ∧
    u 5 = r 2 ∧ u 6 = r 6 ∧ u 7 = BitVec.ofNat 64 v ∧ u 0 = r 7 ∧ Forward u ∧ Keeps [15] u r ∧
    ProgramFrame p fs r m heap ∧ Changes [(r 4 - 4184#64, 4184)] m heap ∧
    HeldScript (user p) H (r 7) bytes s heap

set_option maxRecDepth 65536 in
/-- The tests of the size and of the first two bytes. -/
theorem programTest (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (site : ProgramSite p H r bytes s m) :
    Leads p lib ⟨coreAMD64IsWitnessProgramBase, r, f, m, fs⟩ fun t =>
      ProgramBack p H r f fs bytes m t ∨
        ∃ v program, witnessProgram? bytes = some (v, program) ∧
          ProgramFound p H fs r bytes s m v t := by
  have ⟨link, df, stack, top, stackTaken, _, _, _, _, _, script, _, _, offScript, offText, _, _, _,
    _⟩ := site
  have small := script.small
  have place : Shown (reads p) 8 (r 7, 32) := script.object
  have text : Shown (reads p) 1 (s, bytes.length) := script.text
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .isWitnessProgram
  have more : Part (r 4 - 4184#64, 4184) (r 4 - 4184#64, 4192) := .head (by decide)
  have mine := taken_part stackTaken more
  -- The state after the prologue.
  have enter (mid : Memory) (old : Changes [(r 4 - 72#64, 72)] m mid) :
      Changes [(r 4 - 4184#64, 4184)] m mid ∧ HeldScript (user p) H (r 7) bytes s mid := by
    have part : Part (r 4 - 72#64, 72) (r 4 - 4184#64, 4184) := by region
    have old := changes_parts (qs := [(r 4 - 4184#64, 4184)]) old (by simpa using part)
    exact ⟨old, script.after (Since.changes old (by simpa using mine))
      (by simpa using (offScript.symm.mono_right more).symm)
      (by simpa using (offText.symm.mono_right more).symm)⟩
  have back {q : Nat → Word} {g : Flags} {mid : Memory} (frame : ProgramFrame p fs r m mid)
      (old : Changes [(r 4 - 4184#64, 4184)] m mid) (none : witnessProgram? bytes = none)
      (q4 : q 4 = r 4 - 72#64) (q1 : q 1 = 0#64) (df : Forward q) (kept : Keeps [15] q r) :
      Leads p lib ⟨coreAMD64IsWitnessProgramBase + 106#64, q, g, mid, fs⟩ fun t =>
        ProgramBack p H r f fs bytes m t ∨ ∃ v program, witnessProgram? bytes = some (v, program) ∧
          ProgramFound p H fs r bytes s m v t :=
    .mono (programEnd host site frame (Since.changes (H := H) old (by simpa using mine)
      |>.keeps.parts (by simp [programRanges, Part.refl])) q4 df kept (.inl ⟨none, q1, old⟩)) fun _
        => .inl
  rcases script.place with ⟨size, le, rfl⟩ | ⟨size, start⟩
  · x_run code' 106 144 207 89
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    refine leads_pause (known := fun mid => Changes [(r 4 - 72#64, 72)] m mid ∧
      ProgramFrame p fs r m mid) ⟨by region, ?_⟩ ?_
    · constructor <;> x_fact
    rintro mid ⟨stores, frame⟩
    obtain ⟨old, script⟩ := enter mid stores
    clear stores enter code
    replace old := fun _ : Unit => old
    have code' := frame.code .isWitnessProgram
    x_run code' 106 144 192 207
    rw [toNat_small32 (by omega)]
    refine leads_branch (fun few => ?_) fun more => ?_
    · x_run code' 106
      exact back frame (old ()) (program_size (by omega)) (by x_fact) (by x_fact) (by x_fact)
        (by x_keeps)
    obtain ⟨op, len, rest, rfl⟩ := program_shape (bytes := bytes) (by omega)
    have zero := script.byte (i := 0) (by simp)
    have one := script.byte (i := 1) (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at zero one
    have two : Shown (reads p) 1 (r 7, 2) := by
      have := shown_slice (o := 0) (k := 2) text (by simp)
      rwa [BitVec.add_zero] at this
    by_cases op0 : op = 0
    · subst op0
      x_run code' 104 106 205 207
      x_run code' 104 106 205 207
      simp only [byte_word len.toNat_lt, wide_small (a := (0 :: len :: rest).length) (by omega)]
      rw [← BitVec.ofNat_add]
      refine leads_branch (fun yes => ?_) fun no => ?_
      · have yes := (ofNat_same (a := len.toNat + 2) (b := (0 :: len :: rest).length)
          (by have := len.toNat_lt; omega) (by omega)).mp yes
        x_run code' 207
        refine .done (.inr ⟨0, rest, ?_, rfl, rfl, by x_fact, by x_fact, by x_fact, by x_fact,
          by x_fact, by x_fact, by dsimp only; x_keeps, frame, old (), script⟩)
        rw [program_zero (by omega) (by omega), ite_eq_left yes]
      · x_run code' 106
        refine back frame (old ()) ?_ (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
        rw [program_zero (by omega) (by omega), ite_eq_right fun eq => no (by rw [eq])]
    · have byte := op.toNat_lt
      x_run code' 104 106 205 207
      refine leads_branch (fun zero => absurd zero fun eq => op0 ?_) fun _ => ?_
      · exact UInt8.toNat_inj.mp ((byteWord_zero byte).mp eq)
      x_run code' 104 106 207
      simp only [byte_word byte]
      refine leads_branch (fun far => ?_) fun near => ?_
      · refine back frame (old ()) ?_ (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
        rw [program_other op0 (by omega) (by omega), ite_eq_right fun h =>
          (byte_distance byte).mp far h.1]
      obtain ⟨low, high⟩ := not_not.mp (mt (byte_distance byte).mpr near)
      x_run code' 104 106 207
      simp only [byte_word len.toNat_lt, wide_small (a := (op :: len :: rest).length) (by omega)]
      rw [← BitVec.ofNat_add]
      refine leads_branch (fun yes => ?_) fun no => ?_
      · have yes := (ofNat_same (a := len.toNat + 2) (b := (op :: len :: rest).length)
          (by have := len.toNat_lt; omega) (by omega)).mp yes
        x_run code' 207
        refine .done (.inr ⟨op.toNat - 0x50, rest, ?_, rfl, rfl, by x_fact, by x_fact, by x_fact,
          ?_, by x_fact, by x_fact, by dsimp only; x_keeps, frame, old (), script⟩)
        · rw [program_other op0 (by omega) (by omega), ite_eq_left ⟨⟨low, high⟩, yes⟩]
        · x_fact
          exact byte_number low high
      · refine back frame (old ()) ?_ (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
        rw [program_other op0 (by omega) (by omega), ite_eq_right fun h => no (by rw [h.2])]
  · x_run code' 96 106 144 207 89
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    refine leads_pause (known := fun mid => Changes [(r 4 - 72#64, 72)] m mid ∧
      ProgramFrame p fs r m mid) ⟨by region, ?_⟩ ?_
    · constructor <;> x_fact
    rintro mid ⟨stores, frame⟩
    obtain ⟨old, script⟩ := enter mid stores
    have startNow : readLE mid (r 7) 8 = s := by
      have := changes_copy old (a := r 7) (n := 32)
        (by simpa using (offScript.symm.mono_right more).symm)
      x_fact
    clear stores enter code
    replace old := fun _ : Unit => old
    have code' := frame.code .isWitnessProgram
    x_run code' 106 144
    refine leads_branch (fun yes => ?_) fun no => ?_
    swap
    · x_run code' 106
      exact back frame (old ()) (program_size fun h => no ((block_range small).mpr h))
        (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
    obtain ⟨least, most⟩ := (block_range small).mp yes
    obtain ⟨op, len, rest, rfl⟩ := program_shape (bytes := bytes) (by omega)
    have zero := script.byte (i := 0) (by simp)
    have one := script.byte (i := 1) (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at zero one
    have two : Shown (reads p) 1 (s, 2) := by
      have := shown_slice (o := 0) (k := 2) text (by simp)
      rwa [BitVec.add_zero] at this
    by_cases op0 : op = 0
    · subst op0
      x_run code' 104 106 205 207
      x_run code' 104 106 205 207
      simp only [byte_word len.toNat_lt, block_count (n := (0 :: len :: rest).length) small]
      rw [← BitVec.ofNat_add]
      refine leads_branch (fun yes => ?_) fun no => ?_
      · have yes := (ofNat_same (a := len.toNat + 2) (b := (0 :: len :: rest).length)
          (by have := len.toNat_lt; omega) (by omega)).mp yes
        x_run code' 207
        refine .done (.inr ⟨0, rest, ?_, rfl, rfl, by x_fact, by x_fact, by x_fact, by x_fact,
          by x_fact, by x_fact, by dsimp only; x_keeps, frame, old (), script⟩)
        rw [program_zero (by omega) (by omega), ite_eq_left yes]
      · x_run code' 106
        refine back frame (old ()) ?_ (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
        rw [program_zero (by omega) (by omega), ite_eq_right fun eq => no (by rw [eq])]
    · have byte := op.toNat_lt
      x_run code' 104 106 205 207 89
      refine leads_branch (fun zero => absurd zero fun eq => op0 ?_) fun _ => ?_
      · exact UInt8.toNat_inj.mp ((byteWord_zero byte).mp eq)
      x_run code' 104 106 207 89
      simp only [byte_word byte]
      refine leads_branch (fun far => ?_) fun near => ?_
      · refine back frame (old ()) ?_ (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
        rw [program_other op0 (by omega) (by omega), ite_eq_right fun h =>
          (byte_distance byte).mp far h.1]
      obtain ⟨low, high⟩ := not_not.mp (mt (byte_distance byte).mpr near)
      x_run code' 104 106 207 89
      simp only [byte_word len.toNat_lt, block_count (n := (op :: len :: rest).length) small]
      rw [← BitVec.ofNat_add]
      refine leads_branch (fun yes => ?_) fun no => ?_
      · have yes := (ofNat_same (a := len.toNat + 2) (b := (op :: len :: rest).length)
          (by have := len.toNat_lt; omega) (by omega)).mp yes
        x_run code' 89
        x_run code' 207
        refine .done (.inr ⟨op.toNat - 0x50, rest, ?_, rfl, rfl, by x_fact, by x_fact, by x_fact,
          ?_, by x_fact, by x_fact, by dsimp only; x_keeps, frame, old (), script⟩)
        · rw [program_other op0 (by omega) (by omega), ite_eq_left ⟨⟨low, high⟩, yes⟩]
        · x_fact
          exact byte_number low high
      · refine back frame (old ()) ?_ (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
        rw [program_other op0 (by omega) (by omega), ite_eq_right fun h => no (by rw [h.2])]

end BtcLean.Impl.ISA.X86.Chain
