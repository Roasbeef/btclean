import BtcLean.Impl.ISA.RV64.VerifyKeyHashSignatureEncodingReturn
import BtcLean.Impl.ISA.Core.ScriptRange

/-!
  # Input to the RV64 strict signature encoding helper

  The checker receives a vector including the method byte. Only
  proved in-bounds offsets can supply byte loads. Every branch
  returns to the same guard check.

  Checked claims:
  * All unsigned values are bounded by 255.
  * Each live byte is readable and equals the corresponding Script byte.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {p : Word} {xs : List UInt8}
  {i j a b : Nat} {ok : Bool}

/-- Both the executable span and every byte of the strict helper
come from the pinned image in the current memory. -/
def Linked (m : Memory) : Prop :=
  Text.Mapped coreRV64IsValidSignatureEncodingBase coreRV64IsValidSignatureEncoding m ∧
  TextAccess permissions coreRV64IsValidSignatureEncodingBase
    coreRV64IsValidSignatureEncoding.size

/-- The helper takes 32 bytes below its caller's saved registers. -/
def frame : Word := encodingFrame + -32

/-- The encoding checks keep the frame, guard pointer, platform
registers and all twelve callee-saved registers. -/
def Live (r q : Nat → Word) : Prop :=
  q 2 = frame ∧ q 14 = 0x6028 ∧ q 3 = r 3 ∧ q 4 = r 4 ∧ q 8 = r 8 ∧ q 9 = r 9 ∧
  q 18 = r 18 ∧ q 19 = r 19 ∧ q 20 = r 20 ∧ q 21 = r 21 ∧ q 22 = r 22 ∧
  q 23 = r 23 ∧ q 24 = r 24 ∧ q 25 = r 25 ∧ q 26 = r 26 ∧ q 27 = r 27

/-- Every strict encoding decision enters the shared guard check
with its result in the integer return register. -/
def Decision (r : Nat → Word) (m : Memory) (ok : Bool) (s : State) : Prop :=
  s.pc = coreRV64IsValidSignatureEncodingBase + 48 ∧ Live r s.regs ∧
    s.regs 10 = (if ok then 1 else 0) ∧ s.mem = m

/-- This is the same unsigned byte used by the independent rule. -/
def octet (xs : List UInt8) (i : Nat) : Nat := (xs.getD i 0).toNat

/-- Each unsigned byte fits in the low eight bits. -/
theorem octet_lt (xs : List UInt8) (i : Nat) : octet xs i < 256 :=
  (xs.getD i 0).toBitVec.isLt

/-- Every live offset gives an actual permitted one-byte load.
The offset order matches the original vector including the method. -/
def Input (m : Memory) (p : Word) (xs : List UInt8) : Prop :=
  ∀ i, i < xs.length →
    DataAccess permissions.readable (p + word i) 1 ∧
    readLE m (p + word i) 1 = word (octet xs i)

/-- A readable vector gives the checked byte at every in-bounds
offset. The default of the independent rule is never loaded. -/
theorem input {stop : Word} (range : Core.ScriptRange m p stop xs)
    (access : Span permissions.readable p xs.length) : Input m p xs := by
  intro i hi
  refine ⟨⟨Nat.mod_one _, access.field i 1 (by omega)⟩, ?_⟩
  rw [readByte, range.contents i hi, octet, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]
  change xs[i].toBitVec.zeroExtend 64 = word xs[i].toBitVec.toNat
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide), word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := xs[i].toBitVec.isLt; omega)]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
