import BtcLean.Impl.ISA.BlockRules.ScriptKinds
import BtcLean.Impl.ISA.RV64.Chain.Go.TextByte

/-!
  # The bytes that a compiled test of a script reads

  btcd recognizes the script of a payment to a script hash by its length and three bytes. The
  compiler has copied this test into each caller. The test for a witness program is similar.

  Checked claims:
  * `Text.nth`: one byte of a byte string.
  * `HashBytes`, `hash_bytes`: the test compares three bytes.
  * `ProgramBytes`, `program_bytes`: the test for a witness program reads two bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE readByte)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open BtcLean.Script

variable {G : Program} {S : Given} {d : Word} {xs script : List UInt8} {i : Nat}

/-- One byte of a byte string. -/
theorem Text.nth (h : Text G S d xs) (lt : i < xs.length) :
    readLE S.start (d + BitVec.ofNat 64 i) 1 = BitVec.ofNat 64 xs[i].toNat := by
  have low := xs[i].toNat_lt
  apply BitVec.eq_of_toNat_eq
  rw [readByte, h.value i lt, BitVec.toNat_setWidth, UInt8.toNat_toBitVec, BitVec.toNat_ofNat]

/-- What the compiled test for the script of a payment to a script hash reads. -/
structure HashBytes (G : Program) (S : Given) (d : Word) (script : List UInt8) (a b c : UInt8) :
    Prop where
  /-- The script can be read. -/
  shown : Shown G.p.readable 1 (d, 23)
  /-- No function changes it. -/
  own : Within S.I (d, 23)
  /-- The first byte. -/
  first : readLE S.start d 1 = BitVec.ofNat 64 a.toNat
  /-- The second byte. -/
  second : readLE S.start (d + 1#64) 1 = BitVec.ofNat 64 b.toNat
  /-- The last byte. -/
  last : readLE S.start (d + 22#64) 1 = BitVec.ofNat 64 c.toNat
  /-- The test. -/
  test : isPayToScriptHash script = true ↔ 169#64 = BitVec.ofNat 64 a.toNat ∧
    20#64 = BitVec.ofNat 64 b.toNat ∧ 135#64 = BitVec.ofNat 64 c.toNat
  /-- The pointer behind the second byte is not nil. -/
  some : d + 2#64 ≠ 0#64

/-- The test compares three bytes. -/
theorem hash_bytes (text : Text G S d script) (size : script.length = 23) :
    ∃ a b c, HashBytes G S d script a b c := by
  refine ⟨script[0], script[1], script[22], size ▸ text.shown, size ▸ text.own, ?_,
    text.nth (by omega), text.nth (by omega), ?_, ?_⟩
  · have := text.nth (i := 0) (by omega)
    rwa [show d + BitVec.ofNat 64 0 = d from BitVec.add_zero d] at this
  · rw [hash_script, byte_test (by decide), byte_test (by decide), byte_test (by decide)]
    simp only [size, true_and, List.getElem?_eq_getElem (show 0 < script.length by omega),
      List.getElem?_eq_getElem (show 1 < script.length by omega),
      List.getElem?_eq_getElem (show 22 < script.length by omega), Option.some.injEq]
    exact .rfl
  · have fits := text.shown.read.1
    rw [size] at fits
    intro zero
    have := congrArg BitVec.toNat zero
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero] at this
    dsimp only at fits
    omega

/-- A script of another length is not such a script. -/
theorem hash_size (size : script.length ≠ 23) : isPayToScriptHash script = false := by
  rw [← Bool.not_eq_true, hash_script]
  exact fun all => size all.1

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
