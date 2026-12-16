import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxHead

/-!
  # The RV64 lax SEQUENCE length field

  Checked claims:
  * Long and short headers advance to exactly the suffix selected by the lax reader.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

/-- An accepted sequence names the suffix at the first INTEGER test.
An exhausted or truncated header reaches the failure epilogue. -/
def Sequence (r : Nat → Word) (m : Memory) (n : Nat) (rest : Option (List UInt8)) (s : State) :
    Prop :=
  match rest with
  | none => Failed r m s
  | some xs => s.pc = coreRV64ParseDerLaxBase + 158 ∧ Live false r r n s.regs ∧ s.mem = m ∧
      ∃ i, s.regs 15 = word i ∧ Input m n i xs

/-- The long SEQUENCE length skips the requested bytes after the length byte.
The helper ignores their value but checks that all of them are present. -/
theorem extended (image : Linked m) (live : Live false r r n q)
    (data : Input m n 2 xs) (loaded : q 14 = word tag.toNat) (long : 0x80 ≤ tag.toNat) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 396, q, m⟩
      (Sequence r m n (Der.skipSequenceLength (tag :: xs))) := by
  obtain ⟨mapped, ex⟩ := image
  rw [Der.skipSequenceLength, ite_eq_right (by omega)]
  have eq := data.whole
  have lt := data.bound
  rv_window mapped ex
  rw [loaded, live.2.1]
  have diff (i j : Nat) (le : j ≤ i) : word i + -word j = word (i - j) := by
    rw [← BitVec.sub_eq_add_neg, Tokenizer.word_sub le]
  rw [show word n + -2 = word (n - 2) from diff n 2 (by omega),
    show word tag.toNat + -128 = word (tag.toNat - 128) from diff _ _ long]
  have tagLt := tag.toNat_lt
  by_cases fit : tag.toNat - 0x80 ≤ xs.length
  · rw [ite_eq_left fit, ite_eq_right (by simp [word]; omega)]
    rv_window mapped ex
    rw [loaded]
    refine ⟨_, .refl, rfl, ⟨live.1, live.2.1, live.2.2.1, trivial⟩, rfl, _, ?_, data.drop fit⟩
    change word tag.toNat + -word 126 = _
    rw [diff _ _ (by omega)]
    exact congrArg word (by omega)
  rw [ite_eq_right fit, ite_eq_left (by simp [word]; omega)]
  exact ⟨_, .refl, rfl, live.1.1, live.2.2.1, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
