import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReadCall

/-!
  # The actual suffix supplied to GetScriptOp

  The reader sees the unmodified suffix of the locking script. At the
  end the suffix is empty and both pointers equal the one-past-end address.

  Checked claims:
  * All cursor positions through 25 supply the real reader entry conditions.
  * The code and the remaining bytes are disjoint from all three write regions.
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

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Script (payToPubKeyHashScript)
open VerifySequenceFixture (readable writable)

/-- The input to the null-output token reader at a given byte position. -/
def lockTail (hash : List UInt8) (idx : Nat) : List UInt8 :=
  (payToPubKeyHashScript hash).drop idx

/-- Dropping the already consumed bytes leaves the exact remaining size. -/
theorem lockTail_length (size : hash.length = 20) :
    (lockTail hash idx).length = 25 - idx := by
  rw [lockTail, List.length_drop, Spend.keyHashLength size]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every readable suffix uses the actual start, original end and
bytes of the script still resident in the first object. -/
theorem DeleteInputs.suffix (h : DeleteInputs hash signature data m)
    (size : hash.length = 20) (bound : idx ≤ 25) :
    Core.ScriptRange m (lockAt idx) (checkFrame + 81) (lockTail hash idx) := by
  have prog : Core.ScriptRange m (checkFrame + 56) (checkFrame + 81)
      (payToPubKeyHashScript hash) := by
    rw [Spend.keyHashEncoding size]
    exact h.code
  exact prog.drop (by rwa [Spend.keyHashLength size] : idx ≤ (payToPubKeyHashScript hash).length)

/-- All three write regions are disjoint from both the loaded code
and the locking suffix, including at the end of the script. -/
theorem DeleteView.readerEntry (h : DeleteView hash signature kept data r idx m)
    (call : ReaderCall q) (size : hash.length = 20) (bound : idx ≤ 25) :
    (GetOp.area q).Entry 112 coreRV64GetOpBase coreRV64GetOp m
      (lockAt idx) (q 11) (lockTail hash idx) := by
  rw [call.area, call.2.2.2.1]
  obtain ⟨it, dst, sep, a, b, c⟩ := readArea_fields
  refine ⟨it, dst, sep, ⟨away (by decide +kernel), away (by decide +kernel),
    away (by decide +kernel)⟩,
    h.inputs.image.mapped size (imageIndex coreRV64GetOpBase) rfl (by decide +kernel),
    ?_, h.inputs.suffix size bound, h.locals.2.2.1⟩
  have len : idx + (lockTail hash idx).length ≤ 25 := by rw [lockTail_length size]; omega
  exact ⟨a.field idx _ len, b.field idx _ len, c.field idx _ len⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
