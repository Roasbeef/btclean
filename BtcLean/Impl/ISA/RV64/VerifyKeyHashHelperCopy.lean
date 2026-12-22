import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperInline
import BtcLean.Impl.ISA.RV64.ForwardCopy

/-!
  # The RV64 EvalChecksig script copy

  The kernel checks the two blocks of one loop iteration from the
  linked image. ForwardCopy.run supplies the finite trace for all bytes.

  Checked claims:
  * The inline destination contains the original 25 bytes of the script.
  * All other reads and all live arguments are unchanged.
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

open scoped ForwardCopy

/-- The linked loop copies all 25 bytes into the inline buffer. It preserves
the saved arguments, the length word and all reads outside the destination. -/
theorem copyCheckScript {bits : Word}
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (liveRegs : CheckLive array r bits) (cursors : CheckCursor 0 r) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 350, r, m⟩ (fun u =>
      u.pc = coreRV64EvalCheckSigBase + 366 ∧ CheckLive array u.regs bits ∧
      u.regs 3 = r 3 ∧ u.regs 4 = r 4 ∧
      Core.Copy.Prefix m u.mem 0x10000 (checkFrame + 56) 25 25) := by
  obtain ⟨t, trace, next, copied, _, _, regs⟩ := ForwardCopy.run
    (fromReg := 12) (toReg := 6) (tmp := 15) (limit := 14)
    (pc := coreRV64EvalCheckSigBase + 350) (done := coreRV64EvalCheckSigBase + 366)
    (src := 0x10000) (dst := checkFrame + 56) (n := 25) (r := r) mapped ex
    (readable (by decide)) (writable (by decide) (by decide))
    (away (by decide)) (by decide) (by decide) cursors.2.1 cursors.1 cursors.2.2 (by decide)
    (by rv_copy_step ex)
  exact ⟨t, trace, next, by simpa (disch := decide) only [CheckLive, regs] using liveRegs,
    regs 3 (by decide), regs 4 (by decide), copied⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
