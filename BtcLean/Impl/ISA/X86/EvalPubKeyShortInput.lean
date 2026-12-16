import BtcLean.Impl.ISA.X86.EvalPubKeyDerInput
import BtcLean.Impl.ISA.Core.SecpShortPair

/-!
  # The two measured INTEGER payloads of a short-form DER signature

  Byte reads come from the shortened signature. The second header
  starts after the entire first payload, including its leading zeros.

  Checked claims:
  * The input determines each header and both payload addresses.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)
open BtcLean.Impl.ISA.Core.SecpParse

set_option maxRecDepth 65536

variable {m : Memory} {data : Word} {a b body : List UInt8} {x y : Nat}

/-- The two encoded counts and complete padded payloads reside at the
offsets selected by the two short-form header checks. -/
structure ShortInput (m : Memory) (data : Word) (a b : List UInt8) (x y : Nat) : Prop where
  /-- The first four bytes establish both outer tags and lengths. -/
  header : readLE m data 1 = 48 ∧
    readLE m (data + 1) 1 = word (4 + (x + a.length) + (y + b.length)) ∧
    readLE m (data + 2) 1 = 2 ∧ readLE m (data + 3) 1 = word (x + a.length)
  /-- The second header follows the first payload. -/
  second : readLE m (data + word (4 + (x + a.length))) 1 = 2 ∧
    readLE m (data + word (5 + (x + a.length))) 1 = word (y + b.length)
  /-- The first payload includes its complete padding. -/
  left : FieldAt m (data + 4) (shortContent a x)
  /-- The second payload also includes its complete padding. -/
  right : FieldAt m (data + word (6 + (x + a.length))) (shortContent b y)

private theorem shortWord {n : Nat} (fit : n < 128) :
    (UInt8.ofNat n).toBitVec.zeroExtend 64 = word n := by
  apply BitVec.eq_of_toNat_eq
  simp [word]
  omega

/-- Both integer headers and padded source ranges come from the original
shortened signature. -/
theorem FieldAt.short (h : FieldAt m data body) (pair : ShortPair body a b x y) :
    ShortInput m data a b x y := by
  rw [pair.bytes] at h
  obtain ⟨pre, r⟩ := FieldAt.append.mp h
  obtain ⟨pre, second⟩ := FieldAt.append.mp pre
  obtain ⟨header, l⟩ := FieldAt.append.mp pre
  have size : (shortContent a x).length = x + a.length := by simp [shortContent]
  simp only [List.length_append, size, List.length_cons, List.length_nil] at second r
  rw [show 4 + (x + a.length) + 2 = 6 + (x + a.length) by omega] at r
  have fit := pair.fit
  refine ⟨?_, ?_, l, r⟩
  · have first := header 0 (by simp)
    rw [show word 0 = 0#64 by rfl, BitVec.add_zero] at first
    simp only [Btcd.RiscV.readByte]
    exact ⟨congrArg (BitVec.zeroExtend 64) first,
      (congrArg (BitVec.zeroExtend 64) (header 1 (by simp))).trans (shortWord fit),
      congrArg (BitVec.zeroExtend 64) (header 2 (by simp)),
      (congrArg (BitVec.zeroExtend 64) (header 3 (by simp))).trans (shortWord (by omega))⟩
  have next := second 0 (by simp)
  have last := second 1 (by simp)
  rw [show word 0 = 0#64 by rfl, BitVec.add_zero] at next
  rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add,
    show 4 + (x + a.length) + 1 = 5 + (x + a.length) by omega] at last
  simp only [Btcd.RiscV.readByte]
  exact ⟨congrArg (BitVec.zeroExtend 64) next,
    (congrArg (BitVec.zeroExtend 64) last).trans (shortWord (by omega))⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
