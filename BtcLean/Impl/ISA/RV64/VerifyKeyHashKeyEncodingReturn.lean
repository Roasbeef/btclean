import BtcLean.Impl.ISA.RV64.VerifyKeyHashKeyEncoding

/-!
  # The RV64 key encoding epilogue

  The flags-off path checks its saved guard and returns one through
  the incoming link. The two stores use a strict subrange of the
  retired deletion frame.

  Checked claims:
  * keySpills_frame keeps both key-encoding writes below the helper.
  * returnKeyEncoding reaches the real caller with the success bit.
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

/-- The guard and link are the only writes of the short encoding path. -/
theorem keySpills_frame (m : Memory) (r : Nat → Word) :
    Framed m (keySpills m r) deleteScratch 336 := by
  intro a k gap
  unfold keySpills
  erw [(gap.storeField 328 8 (by decide)).read_store _ _,
    (gap.storeField 312 8 (by decide)).read_store _ _]

/-- The decoded key-encoding epilogue reads the saved guard and link,
restores the stack and returns one without changing any other caller save. -/
theorem returnKeyEncoding
    (mapped : Text.Mapped coreRV64CheckPubKeyEncodingBase coreRV64CheckPubKeyEncoding m)
    (ex : TextAccess permissions coreRV64CheckPubKeyEncodingBase
      coreRV64CheckPubKeyEncoding.size)
    (top : r 2 = checkFrame) (even : r 1 &&& ~~~1 = r 1)
    (stack : q 2 = checkFrame + -32) (cell : q 16 = 0x6028) (ok : q 10 = 1)
    (keep : ∀ j, j ∈ [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] → q j = r j)
    (saved : readLE m (checkFrame + -24) 8 = 0xc0ffee)
    (link : readLE m (checkFrame + -8) 8 = r 1) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64CheckPubKeyEncodingBase + 72, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64CheckPubKeyEncodingBase coreRV64CheckPubKeyEncoding.size) :=
    Need.some.mpr ex
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [stack, cell]
  erw [saved, guard]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  refine ⟨access (by decide), ?_⟩
  erw [link, even]
  exact ⟨rfl, ⟨rfl, top.symm, keep 3 (by decide), keep 4 (by decide), keep 8 (by decide),
    keep 9 (by decide), keep 18 (by decide), keep 19 (by decide), keep 20 (by decide),
    keep 21 (by decide), keep 22 (by decide), keep 23 (by decide), keep 24 (by decide),
    keep 25 (by decide), keep 26 (by decide), keep 27 (by decide)⟩, ok, trivial⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
