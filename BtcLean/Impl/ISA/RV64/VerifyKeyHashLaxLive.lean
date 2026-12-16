import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxInput

/-!
  # Registers at the checked RV64 length branches

  Checked claims:
  * The signed byte branch selects the extended form exactly for bytes at least 128.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

/-- The checked parser image and its execute permission. -/
def Linked (m : Memory) : Prop :=
  Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m ∧
    TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size

/-- An unsuccessful parse reaches the shared failure epilogue with a zero result. -/
def Failed (r : Nat → Word) (m : Memory) (s : State) : Prop :=
  s.pc = coreRV64ParseDerLaxBase + 98 ∧ DerLive r s.regs ∧ s.regs 10 = 0 ∧ s.mem = m

/-- The second length reader also keeps the first field's start and length. -/
def Live (upper : Bool) (r old : Nat → Word) (n : Nat) (q : Nat → Word) : Prop :=
  PairHeld r q ∧ q 8 = word n ∧ q 10 = 0 ∧
    (if upper then q 15 = old 15 ∧ q 12 = old 12 else True)

/-- The position of the first field is in x15 and the second in x22. -/
def index (upper : Bool) : Nat := if upper then 22 else 15

/-- The payload length of the first field is in x12 and the second in x23. -/
def width (upper : Bool) : Nat := if upper then 23 else 12

/-- The shift pair sign-extends every long-form tag to a negative word. -/
theorem negative (long : 128 ≤ tag.toNat) :
    let x := word tag.toNat
    let v := (((x.truncate 32) <<< 24).signExtend 64).truncate 32
    decide (((v.sshiftRight 24).signExtend 64).toInt < (0 : Word).toInt) = true := by
  have all : ∀ j : Fin 256, 128 ≤ j.val →
      let x := word j.val
      let v := (((x.truncate 32) <<< 24).signExtend 64).truncate 32
      decide (((v.sshiftRight 24).signExtend 64).toInt < (0 : Word).toInt) = true := by
    decide +kernel
  exact all ⟨tag.toNat, tag.toNat_lt⟩ long

/-- Adding measured byte counts advances the offset without changing its word encoding. -/
theorem offset (i k : Nat) : word i + word k = word (i + k) :=
  (BitVec.ofNat_add ..).symm

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
