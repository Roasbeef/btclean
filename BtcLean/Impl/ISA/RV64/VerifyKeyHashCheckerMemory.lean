import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerCopied

/-!
  # Preserving the RV64 key while building the signature

  The signature header and digest occupy the 64 low bytes. All three
  header stores, the digest and the copied key stay below the guard.

  Checked claims:
  * A write confined to the low part of the frame preserves the key,
    saved registers, script code and original inputs.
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

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checker retains both the original key vector and its local
copy, together with the caller objects and the return slots. -/
structure CheckerMemory (hash signature key : List UInt8) (ptr address array : Word)
    (r q : Nat → Word) (m : Memory) : Prop where
  /-- The saved words of the checker still match the entry registers. -/
  saved : CheckerSaved q m
  /-- The original vectors and script refer to their live bytes. -/
  inputs : CodeMemory hash signature key ptr address array r m
  /-- The local array holds exactly the caller's key. -/
  bytes : Core.ScriptRange m checkedKey (checkedKey + word key.length) key

/-- A write below the key array preserves all data required after
the signature allocation and header initialization. -/
theorem CheckerMemory.low (h : CheckerMemory hash signature key ptr address array r q m)
    (frame : Framed m heap deleteFrame 64) (size : hash.length = 20)
    (bound : key.length ≤ 65) : CheckerMemory hash signature key ptr address array r q heap := by
  have inside : Framed m heap deleteFrame 224 :=
    fun _ _ gap => frame _ _ (gap.storeField 0 64 (by decide))
  refine ⟨?_, h.inputs.after (checkerInside inside) size, h.bytes.after ?_⟩
  · unfold Framed at frame
    simpa (disch := exact away (by decide)) only [CheckerSaved, frame] using h.saved
  have gap : DisjointRead deleteFrame 64 checkedKey 65 := away (by decide)
  exact fun _ hi => frame.byte gap (hi.trans_le bound)

/-- The completed key copy provides the inputs and the saved words
needed for the next phase of the checker. -/
theorem CopiedKey.memory (h : CopiedKey hash signature key ptr address array r s t) :
    CheckerMemory hash signature key ptr address array r s.regs t.mem :=
  ⟨h.saved, h.inputs, h.bytes⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
