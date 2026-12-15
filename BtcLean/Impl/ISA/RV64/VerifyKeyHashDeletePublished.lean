import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeletePublish

/-!
  # Bytes and length of the shortened RV64 script

  The assignment copies entire words. Only the low four bytes of
  the first word are part of the caller's result.

  Checked claims:
  * publishInline_count reads four at the caller's length field.
  * publishInline_bytes reads exactly the first four retained opcodes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}


/-- The four-byte size store survives all four data stores. -/
theorem publishInline_count (m : Memory) :
    readLE (publishInline m) (checkFrame + 84) 4 = 4 := by
  dsimp only [publishInline, store64]
  rw [(away (by decide) : DisjointRead (checkFrame + 72) 8 (checkFrame + 84) 4).read_store,
    (away (by decide) : DisjointRead (checkFrame + 64) 8 (checkFrame + 84) 4).read_store,
    (away (by decide) : DisjointRead (checkFrame + 80) 4 (checkFrame + 84) 4).read_store,
    (away (by decide) : DisjointRead (checkFrame + 56) 8 (checkFrame + 84) 4).read_store,
    readStoredSize]
  rfl

private theorem publishByte (m : Memory) {i : Nat} (hi : i < 4) :
    publishInline m (lockAt 0 + word i) = m (resultAt 0 + word i) := by
  have low : ((readLE m (resultAt 0) 8) >>> (8 * i)).truncate 8 =
      m (resultAt 0 + word i) := by
    interval_cases i <;> simp only [readLE, word] <;> bv_decide
  rw [← low]
  interval_cases i <;> rfl

/-- The caller receives the four retained bytes from the temporary
object, regardless of any bytes beyond its logical size. -/
theorem publishInline_bytes (content : Core.ScriptRange m (resultAt 0) (resultAt 4)
    [118, 169, 136, 172]) :
    Core.ScriptRange (publishInline m) (lockAt 0) (lockAt 4) [118, 169, 136, 172] :=
  ⟨rfl, by decide, fun i hi => (publishByte m hi).trans (content.contents i hi)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
