import BtcLean.Impl.ISA.BlockRules.ScriptKinds
import BtcLean.Impl.ISA.RV64.Chain.Go.TextByte

/-!
  # The bytes that a compiled test for a witness program reads

  btcd recognizes a witness program by its length and two bytes. The compiler has copied this test
  into each caller.

  Checked claims:
  * `program_bytes`: the test reads two bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open BtcLean.Script

variable {G : Program} {S : Given} {d : Word} {script : List UInt8}

/-- What the compiled test for a witness program reads. -/
structure ProgramBytes (G : Program) (S : Given) (d : Word) (script : List UInt8) (a b : UInt8) :
    Prop where
  /-- The two bytes can be read. -/
  shown : Shown G.p.readable 1 (d, 2)
  /-- No function changes them. -/
  own : Within S.I (d, 2)
  /-- The opcode of the version. -/
  first : readLE S.start d 1 = BitVec.ofNat 64 a.toNat
  /-- The length of the program. -/
  second : readLE S.start (d + 1#64) 1 = BitVec.ofNat 64 b.toNat
  /-- The test. -/
  test : (witnessProgram? script).isSome ↔ (BitVec.ofNat 64 a.toNat = 0#64 ∨
    ¬15 < (BitVec.ofNat 64 a.toNat + 18446744073709551535#64 &&& 255#64).toNat) ∧
      BitVec.ofNat 64 script.length + 18446744073709551614#64 = BitVec.ofNat 64 b.toNat

/-- The test reads two bytes of a script with the right length. -/
theorem program_bytes (text : Text G S d script) (four : 4 ≤ script.length)
    (few : script.length ≤ 42) : ∃ a b, ProgramBytes G S d script a b := by
  match script with
  | op :: size :: program =>
    refine ⟨op, size, (text.left (xs := [op, size])).shown, (text.left (xs := [op, size])).own,
      text.byte, text.behind.byte, ?_⟩
    rw [version_zero, keys_test, not_not, rest_test four few]
    constructor
    · intro is
      by_contra no
      rw [program_none fun all => no ⟨all.2.2.1, all.2.2.2⟩] at is
      cases is
    · intro all
      rw [program_some four few all.1 all.2]
      rfl

end BtcLean.Impl.ISA.RV64.Go
