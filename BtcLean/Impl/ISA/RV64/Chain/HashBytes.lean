import BtcLean.Impl.ISA.BlockRules.ScriptKinds
import BtcLean.Impl.ISA.RV64.Chain.Go.TextNth

/-!
  # The compiled test for the script of a payment to a script hash

  btcd recognizes such a script by its length and three bytes. The compiler has copied this test
  into each caller.

  Checked claims:
  * `hash_bytes`: the test compares three bytes.
  * `hash_size`: a script of another length is not such a script.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open BtcLean.Script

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

variable {G : Program} {S : Given} {d : Word} {script : List UInt8} {i : Nat}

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

end BtcLean.Impl.ISA.RV64.Go
