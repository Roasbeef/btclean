import BtcLean.Impl.ISA.RV64.VerifyKeyHashLengthInsert

/-!
  # Inline header bytes in the RV64 signature builder

  The direct, PUSHDATA1 and PUSHDATA2 branches write different
  lengths into the same inline vector. A script range records their order.

  Checked claims:
  * The first byte of the header is the byte already in the object.
  * One, two and three bytes determine the exact inline range.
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

variable {bytes : List UInt8} {p q thirdByte : UInt8}

variable [room : StackRoom (BitVec 64)]

/-- An inline header records both the length field and all payload bytes
in the exact order read by Core. -/
def InlineHeader (m : Memory) (bytes : List UInt8) : Prop :=
  readLE m (pushObject + 28) 4 = word bytes.length ∧
  Core.ScriptRange m pushObject (pushObject + word bytes.length) bytes

omit room in
/-- The size and the byte at offset zero form a complete direct header. -/
theorem inlineOne (size : readLE m (pushObject + 28) 4 = 1)
    (first : m pushObject = p.toBitVec) : InlineHeader m [p] := by
  refine ⟨size, ⟨?_, ?_, ?_⟩⟩
  · change (pushObject + 1).toNat = pushObject.toNat + 1
    decide
  · exact (by decide : 1 < 2 ^ 31)
  intro i hi
  change i < 1 at hi
  interval_cases i
  exact first

omit room in
/-- The marker followed by one byte forms a complete PUSHDATA1 header. -/
theorem inlineTwo (size : readLE m (pushObject + 28) 4 = 2)
    (first : m pushObject = 76) (second : m (pushObject + 1) = q.toBitVec) :
    InlineHeader m [76, q] := by
  refine ⟨size, ⟨?_, ?_, ?_⟩⟩
  · change (pushObject + 2).toNat = pushObject.toNat + 2
    decide
  · exact (by decide : 2 < 2 ^ 31)
  intro i hi
  change i < 2 at hi
  interval_cases i
  · exact first
  exact second

omit room in
/-- The marker and the two ordered length bytes form a PUSHDATA2 header. -/
theorem inlineThree (size : readLE m (pushObject + 28) 4 = 3)
    (first : m pushObject = 77) (second : m (pushObject + 1) = q.toBitVec)
    (third : m (pushObject + 2) = thirdByte.toBitVec) : InlineHeader m [77, q, thirdByte] := by
  refine ⟨size, ⟨?_, ?_, ?_⟩⟩
  · change (pushObject + 3).toNat = pushObject.toNat + 3
    decide
  · exact (by decide : 3 < 2 ^ 31)
  intro i hi
  change i < 3 at hi
  interval_cases i
  · exact first
  · exact second
  exact third

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The first byte installed by the linked marker call is the first
header byte, before the original payload. -/
theorem AtMarker.first (h : AtMarker hash signature key ptr address array b z y)
    (bound : signature.length ≤ 520) (shape : Spend.signatureHeader signature = p :: bytes) :
    y.mem pushObject = p.toBitVec := by
  have eq := h.head
  rw [Spend.signaturePush bound, shape, List.cons_append, List.head?_cons] at eq
  exact congrArg UInt8.toBitVec (Option.some.inj eq.symm)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
