import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteBegin

/-!
  # Fixed operands of the RV64 signature deletion scan

  The two input scripts lie outside both the deletion routine's frame
  and the reader frame below it. The scan writes to a separate result.

  Checked claims:
  * Both scripts, their exact lengths and the live guard survive all local writes.
  * The actual builder return provides the input bytes and header representation.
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

/-- The null-output script reader reserves 112 bytes below its caller. -/
def deleteScratch : Word := deleteFrame + -112

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The scan reads the two actual objects throughout the loop.
Neither the final result nor a comparison outcome is assumed. -/
structure DeleteInputs (hash signature : List UInt8) (data : Word) (m : Memory) : Prop where
  /-- Both linked functions and the required relocation cells are present. -/
  image : ImageAt hash m
  /-- The caller's guard is the one saved by both callees. -/
  guard : readLE m 0x6028 8 = 0xc0ffee
  /-- The locking script is inline. -/
  length : readLE m (checkFrame + 84) 4 = 25
  /-- The first input contains the original key-hash program. -/
  code : Core.ScriptRange m (checkFrame + 56) (checkFrame + 81)
    (118 :: 169 :: 20 :: (hash ++ [136, 172]))
  /-- The second input describes the selected representation exactly. -/
  size : PatternAt m data (Script.pushEncoding signature).length
  /-- The scanned pattern contains the original hash-type byte. -/
  push : Core.ScriptRange m data (data + word (Script.pushEncoding signature).length)
    (Script.pushEncoding signature)

/-- Setup preserves the canonical pattern from the completed builder
and the first script in the original caller's frame. -/
theorem BuiltPush.inputs {ctx : LoopFrame}
    (h : BuiltPush hash signature key ptr address array data s t b out ctx)
    (call : AtDelete array out z ctx.flags) (bound : signature.length ≤ 520) :
    DeleteInputs hash signature data z.mem := by
  rw [call.mem]
  obtain ⟨length, code⟩ := h.pushed.code.keyHash h.size
  exact ⟨h.pushed.image, h.guard bound, length, code, h.pattern bound, h.pushed.bytes⟩

/-- The scratch area of both routines is disjoint from the static
image and the two possible locations of the encoded push. -/
theorem DeleteInputs.after (h : DeleteInputs hash signature data m)
    (frame : Framed m heap deleteScratch 336) : DeleteInputs hash signature data heap := by
  obtain ⟨loaded, guard, length, code, ⟨pos, bound, count, base, ptr⟩, push⟩ := h
  refine ⟨?_, (frame _ _ (away (by decide))).trans guard,
    (frame _ _ (away (by decide))).trans length, ?_,
    ⟨pos, bound, (frame _ _ (away (by decide))).trans count, base, fun gt =>
      (frame _ _ (away (by decide))).trans (ptr gt)⟩, ?_⟩
  · intro a ha
    have gap : DisjointRead deleteScratch 336 a 1 := by
      apply away
      have low : deleteScratch.toNat = 29728 := rfl
      unfold staticByte at ha
      omega
    simpa [word] using (frame.byte gap (by decide : 0 < 1)).trans (by
      simpa [word] using loaded a ha)
  · apply code.after
    intro i hi
    have lt : i < 25 :=
      hi.trans_eq (Nat.add_left_cancel (code.span.symm.trans (by decide)))
    exact frame.byte (away (by decide)) lt
  apply push.after
  intro i hi
  apply frame.byte _ hi
  rw [base]
  unfold patternData
  split
  · apply away
    rw [show deleteScratch.toNat = 29728 from rfl, show pushObject.toNat = 30152 from rfl]
    omega
  exact (bufferGap (by omega) (by decide)).flip

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
