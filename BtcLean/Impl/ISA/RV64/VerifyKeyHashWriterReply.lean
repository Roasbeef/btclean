import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterRequest

/-!
  # Returning from SHA-256 Write during RV64 signing

  The service reads its three arguments before it writes. Every
  admissible reply can choose its own caller-saved registers and
  private scratch bytes. Neither the input nor the verdict is a
  parameter of the reply.

  Checked claims:
  * A reply exists for each request.
  * Every reply extends the represented byte stream in order and
    preserves reads outside the receiver and private stack.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {before chunk : List UInt8} {ret : Word}

/-- An admitted reply follows the saved link, returns the receiver,
keeps the platform and callee-saved registers and may change the
callee stack after the measured write. -/
def Reply (s t : State) : Prop :=
  t.pc = s.regs 1 ∧ t.regs 10 = s.regs 10 ∧ ParserKept s.regs t.regs ∧
  Framed (Core.Sha.extend s.mem (s.regs 10) (s.regs 11) (s.regs 12)) t.mem
    0x7000 ((s.regs 2).toNat - 0x7000)

/-- Taking no extra scratch changes gives a concrete admissible reply. -/
theorem reply_exists (s : State) : ∃ t, Reply s t :=
  ⟨⟨s.regs 1, s.regs, Core.Sha.extend s.mem (s.regs 10) (s.regs 11) (s.regs 12)⟩,
    rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Each response resumes at the exact caller and returns the receiver
representing the old message followed by the measured input. -/
theorem Request.returned (h : Request before chunk ret s) (ok : Reply s t) :
    t.pc = ret ∧ t.regs 10 = context ∧ ParserKept s.regs t.regs ∧
    Core.Sha.Buffered t.mem context (before ++ chunk) := by
  obtain ⟨link, receiver, keep, frame⟩ := ok
  rw [h.ctx] at frame
  exact ⟨link.trans h.link.1, receiver.trans h.ctx, keep,
    (h.prior.extend h.count.2 h.input.2).after frame h.apart.2.1⟩

/-- Disjoint reads remain unchanged across both the hash update
and the callee's private scratch changes. -/
theorem Request.keeps (h : Request before chunk ret s) (ok : Reply s t)
    {a : Word} {n : Nat} (low : DisjointRead 0x7000 ((s.regs 2).toNat - 0x7000) a n)
    (gap : DisjointRead context 104 a n) : readLE t.mem a n = readLE s.mem a n := by
  have frame := ok.2.2.2
  rw [h.ctx] at frame
  exact (frame _ _ low).trans (Core.Sha.extendFramed _ _ _ _ _ _ gap)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
