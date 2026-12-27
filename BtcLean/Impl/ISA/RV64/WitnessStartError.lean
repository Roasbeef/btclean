import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.RV64.HandlerExit
import BtcLean.Impl.ISA.RV64.TimeBlocks

/-!
  # The ways out of verifyWitnessProgram on RV64

  btcd's verifyWitnessProgram makes five errors for a version-zero program and
  one for an item that is too long. It also returns the errors of its callees.

  Checked claims:
  * Each error block writes a script error to the frame and converts it. Then the
    function returns it.
  * The other ways out return the error of the callee, or nil.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- The entry of the function. -/
abbrev verify : Word := btcdRV64VerifyWitnessProgramBase

/-- The places where the conversion of an error returns to. -/
abbrev exits : List Nat := [346, 654, 896, 950, 1004, 1656, 1542]

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f link : Word}

/-- An error block and its way out. -/
structure Ending (p : Permissions) : Prop where
  /-- The five errors of the program, the error of a long item and the error of a tapscript with
  too many inputs. -/
  refuse : ∀ {off : Nat} {r : Nat → Word} {m : Memory} {f : Word},
    off ∈ [310, 620, 862, 914, 968, 1622, 1508] →
    Mapped verify btcdRV64VerifyWitnessProgram m → r 2 = f →
    Span p.writable f 432 → f.toNat % 8 = 0 → Refuses p verify exits 360 ⟨verify + word off, r, m⟩
  /-- The function returns them. -/
  refused : ∀ {e : Nat} {r : Nat → Word} {m : Memory} {f link : Word}, e ∈ exits →
    Mapped verify btcdRV64VerifyWitnessProgram m → r 2 = f → readLE m f 8 = link →
    link &&& ~~~1 = link →
    Span p.readable f 432 → f.toNat % 8 = 0 →
    Leaves p f 384 link (· ≠ 0) ⟨verify + word e, r, m⟩
  /-- It returns the error of the parser. -/
  bad : ∀ {r : Nat → Word} {m : Memory} {f link : Word},
    Mapped verify btcdRV64VerifyWitnessProgram m →
    r 2 = f → r 10 ≠ 0 → readLE m f 8 = link → link &&& ~~~1 = link → Span p.readable f 432 →
    f.toNat % 8 = 0 → Leaves p f 384 link (· ≠ 0) ⟨verify + word 854, r, m⟩
  /-- It returns nil. -/
  nil : ∀ {r : Nat → Word} {m : Memory} {f link : Word},
    Mapped verify btcdRV64VerifyWitnessProgram m →
    r 2 = f → readLE m f 8 = link → link &&& ~~~1 = link → Span p.readable f 432 →
    f.toNat % 8 = 0 → Leaves p f 384 link (· = 0) ⟨verify + word 1674, r, m⟩

/-- The error for a wrong number of items. -/
private theorem error310
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (write : Span p.writable f 432) (align : f.toNat % 8 = 0) :
    Refuses p verify exits 360 ⟨verify + word 310, r, m⟩ := by
  refine ⟨61, ?_, 40, 346, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 310 36

/-- The error for a wrong hash. -/
private theorem error620
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (write : Span p.writable f 432) (align : f.toNat % 8 = 0) :
    Refuses p verify exits 360 ⟨verify + word 620, r, m⟩ := by
  refine ⟨61, ?_, 29, 654, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 620 34

/-- The error for a long script. -/
private theorem error862
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (write : Span p.writable f 432) (align : f.toNat % 8 = 0) :
    Refuses p verify exits 360 ⟨verify + word 862, r, m⟩ := by
  refine ⟨13, ?_, 56, 896, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 862 34

/-- The error for a empty witness. -/
private theorem error914
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (write : Span p.writable f 432) (align : f.toNat % 8 = 0) :
    Refuses p verify exits 360 ⟨verify + word 914, r, m⟩ := by
  refine ⟨60, ?_, 42, 950, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 914 36

/-- The error for a wrong length. -/
private theorem error968
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (write : Span p.writable f 432) (align : f.toNat % 8 = 0) :
    Refuses p verify exits 360 ⟨verify + word 968, r, m⟩ := by
  refine ⟨62, ?_, 55, 1004, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 968 36

/-- The error for a long item. -/
private theorem error1622
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (write : Span p.writable f 432) (align : f.toNat % 8 = 0) :
    Refuses p verify exits 360 ⟨verify + word 1622, r, m⟩ := by
  refine ⟨14, ?_, 41, 1656, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1622 34

/-- The error for too many inputs of a tapscript. -/
private theorem error1508
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (write : Span p.writable f 432) (align : f.toNat % 8 = 0) :
    Refuses p verify exits 360 ⟨verify + word 1508, r, m⟩ := by
  refine ⟨16, ?_, 39, 1542, by decide, ?_⟩
  rotate_left
  · time_error btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1508 34

/-- The way out at the offset 346. -/
private theorem back346
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 432) (align : f.toNat % 8 = 0) :
    Leaves p f 384 link (· ≠ 0) ⟨verify + word 346, r, m⟩ := by
  subst home
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 346 18
  time_return

/-- The way out at the offset 654. -/
private theorem back654
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 432) (align : f.toNat % 8 = 0) :
    Leaves p f 384 link (· ≠ 0) ⟨verify + word 654, r, m⟩ := by
  subst home
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 654 18
  time_return

/-- The way out at the offset 896. -/
private theorem back896
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 432) (align : f.toNat % 8 = 0) :
    Leaves p f 384 link (· ≠ 0) ⟨verify + word 896, r, m⟩ := by
  subst home
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 896 18
  time_return

/-- The way out at the offset 950. -/
private theorem back950
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 432) (align : f.toNat % 8 = 0) :
    Leaves p f 384 link (· ≠ 0) ⟨verify + word 950, r, m⟩ := by
  subst home
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 950 18
  time_return

/-- The way out at the offset 1004. -/
private theorem back1004
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 432) (align : f.toNat % 8 = 0) :
    Leaves p f 384 link (· ≠ 0) ⟨verify + word 1004, r, m⟩ := by
  subst home
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1004 18
  time_return

/-- The way out at the offset 1656. -/
private theorem back1656
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 432) (align : f.toNat % 8 = 0) :
    Leaves p f 384 link (· ≠ 0) ⟨verify + word 1656, r, m⟩ := by
  subst home
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1656 18
  time_return

/-- The way out at the offset 1542. -/
private theorem back1542
    (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 432) (align : f.toNat % 8 = 0) :
    Leaves p f 384 link (· ≠ 0) ⟨verify + word 1542, r, m⟩ := by
  subst home
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1542 18
  time_return

/-- All ways out of the function. -/
theorem ending (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size) : Ending p where
  refuse mem image stack write align := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact error310 run image stack write align
    · exact error620 run image stack write align
    · exact error862 run image stack write align
    · exact error914 run image stack write align
    · exact error968 run image stack write align
    · exact error1622 run image stack write align
    · exact error1508 run image stack write align
  refused mem image stack home even read align := by
    simp only [exits, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact back346 run image stack home even read align
    · exact back654 run image stack home even read align
    · exact back896 run image stack home even read align
    · exact back950 run image stack home even read align
    · exact back1004 run image stack home even read align
    · exact back1656 run image stack home even read align
    · exact back1542 run image stack home even read align
  bad {r m f link} image stack some_ home even read align := by
    subst home
    numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 854 8
    rw [stack]
    have load := slot_first 8 read align (by decide) (by decide)
    subst eq
    exact ⟨load, even, rfl, trivial, some_, trivial⟩
  nil {r m f link} image stack home even read align := by
    subst home
    numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1674 12
    time_return

end BtcLean.Impl.ISA.RV64.WitnessStart
