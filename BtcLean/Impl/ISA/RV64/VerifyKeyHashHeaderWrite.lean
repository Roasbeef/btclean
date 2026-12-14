import BtcLean.Impl.ISA.RV64.VerifyKeyHashHeaderShift

/-!
  # The RV64 PUSHDATA2 size and byte stores

  The two-byte writer updates the prevector size before storing the
  low and high halves of the original length.

  Checked claims:
  * The observed writes affect exactly the size field and both length bytes.
  * The resulting bytes agree with the little-endian length encoding.
  * The subroutine resumes at the common payload block.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable {n : Nat} {q : Nat → Word}

/-- The PUSHDATA2 writer publishes the size before the low and high bytes. -/
def twoBytes (m : Memory) (n : Nat) : Memory :=
  let m := storeLE 4 m (pushObject + 28) 3
  let m := storeLE 1 m (pushObject + 1) (word n)
  storeLE 1 m (pushObject + 2) (word n >>> 8)

/-- Both length stores and the new size stay inside the inline script. -/
theorem twoBytes_frame (m : Memory) (n : Nat) :
    Framed m (twoBytes m n) pushObject 32 := by
  unfold twoBytes
  iterate 3
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The linked writer stores the low byte first and jumps to the direct
payload block with the updated inline object. -/
theorem writeTwo
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (held : BuildLive r array q) (one : readLE m (pushObject + 28) 4 = 1)
    (cursor : q 9 = pushObject + 1) (len : q 19 = word n) (lo : q 20 = word n) :
    CheckedArrives permissions ⟨coreRV64BuildSignatureScriptBase + 440, q, m⟩ (fun t =>
      t.pc = coreRV64BuildSignatureScriptBase + 82 ∧ BuildLive r array t.regs ∧
      t.mem = twoBytes m n) := by
  have dst : q 18 = pushObject := held.2.2.1
  rv_window mapped ex
  rw [dst, one]
  refine ⟨access (by decide), ?_⟩
  rv_stores mapped ex as after with [cursor, len, lo]
  refine ⟨_, .refl, rfl, ⟨held.1, held.2.1, held.2.2.1, held.2.2.2.1, ?_⟩, rfl⟩
  intro j hj
  have same := held.2.2.2.2 j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact same

/-- The resulting three inline bytes are PUSHDATA2, the low length
byte and the high length byte in that order. -/
theorem twoBytes_header (first : m pushObject = 77) (bound : n ≤ 520) :
    InlineHeader (twoBytes m n) [77, UInt8.ofNat n, UInt8.ofNat (n / 256)] := by
  have high : word n >>> 8 = word (n / 256) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, word, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  apply inlineThree
  · unfold twoBytes
    rw [DisjointRead.read_store (away (by decide)), DisjointRead.read_store (away (by decide)),
      readStoredSize]
    rfl
  · simpa (config := { decide := true }) only [twoBytes, storeLE, ↓reduceIte] using first
  · simp (config := { decide := true }) only [twoBytes, storeLE, ↓reduceIte]
    change (word n).truncate 8 = _
    rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide)]
    rfl
  simp (config := { decide := true }) only [twoBytes, storeLE, ↓reduceIte, high]
  change (word (n / 256)).truncate 8 = _
  rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide)]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
