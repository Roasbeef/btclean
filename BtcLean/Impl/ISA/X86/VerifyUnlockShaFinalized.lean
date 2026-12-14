import BtcLean.Impl.ISA.X86.VerifyUnlockShaFinalize

/-!
  # The modeled x86-64 SHA-256 Finalize return

  Finalize reads only the receiver's chaining state, pending block
  and count to compute the intermediate digest. The original input
  enters the proof through the earlier Write invocation.

  Checked claims:
  * R14 selects all 32 bytes of SHA-256 of the public key.
  * The reply resumes at the next receiver setup with the other
    live bytes preserved.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {fin : State}

/-- At the linked Finalize entry, the modeled method reads the receiver,
publishes the intermediate digest and resumes with arbitrary scratch. -/
def finalizeReply (scratch : Memory) (s : State) : Option State :=
  if s.pc = coreAMD64Sha256FinalizeBase then
    some (hashReturn s 0 (Core.Sha.finalize s.mem (s.regs 7) (s.regs 6)) scratch)
  else none

/-- The intermediate output holds the SHA-256 digest of the key. -/
def DigestAt (m : Memory) (buf : Word) (key : List UInt8) : Prop :=
  ∀ i (hi : i < (Sha256.sha256 key).length), m (buf + word i) = (Sha256.sha256 key)[i].toBitVec

/-- A disjoint frame preserves the 32 output bytes. -/
theorem DigestAt.after {buf base : Word} {n : Nat} (data : DigestAt m buf key)
    (frame : Framed m heap base n) (gap : DisjointRead base n buf 32) :
    DigestAt heap buf key :=
  fun i hi => (frame.byte gap (hi.trans_le (Sha256.sha256_length key).le)).trans (data i hi)

/-- The Finalize reply leaves the digest in the buffer selected by
the caller, preserving the saved addresses for the next operation. -/
structure Finalized (key : List UInt8) (scratch : Memory) (call fin done : State) : Prop where
  /-- The modeled return uses the reached Finalize invocation. -/
  reply : finalizeReply scratch fin = some done
  /-- The caller resumes at the next receiver setup. -/
  pc : done.pc = coreAMD64EvalScriptBase + 9616
  /-- The link has been popped. -/
  top : done.regs 4 = sp
  /-- The frame pointer is unchanged. -/
  bp : done.regs 5 = sp + 1840
  /-- Both saved pointers are restored. -/
  saved : done.regs 13 = reader 20 ∧ done.regs 14 = sp + 1712#64
  /-- The direction flag is clear and the caller keeps its thread and script. -/
  regs : done.fsBase = 0x6000 ∧ done.regs 12 = call.regs 12 ∧ done.directionFlag = false
  /-- The saved intermediate buffer holds the public key's SHA-256. -/
  digest : DigestAt done.mem (done.regs 14) key
  /-- Only the stack scratch and link, receiver and digest areas can differ. -/
  effects : ShaEffects call.mem done.mem

/-- The reached Finalize method returns the digest of Write's actual
input bytes, independently of the contents of its own stack scratch. -/
theorem Finalizing.returned (h : Finalizing key call out fin) (scratch : Memory) :
    ∃ done, Finalized key scratch call fin done := by
  let m := Core.Sha.finalize fin.mem (fin.regs 7) (fin.regs 6)
  have digest : DigestAt m (fin.regs 6) key := h.data.digest h.gap
  have fx : ShaEffects call.mem m := by
    intro a n low ctx dst
    unfold m
    rw [h.receiver, h.dest]
    exact (Core.Sha.finalizeRead ctx dst).trans (h.effects a n low ctx dst)
  have prev := h.entry.resumed (value := 0) m scratch
  obtain ⟨pc, top, tls, df, _, bp, script, buf, mid, _, frame⟩ := prev
  have same := mid.trans h.saved.2
  refine ⟨hashReturn fin 0 m scratch, by rw [finalizeReply, ite_eq_left h.pc],
    pc, top, bp.trans h.regs.2.1, ⟨buf.trans h.saved.1, same.trans h.dest⟩,
    ⟨tls.trans h.regs.1, script.trans h.regs.2.2, df⟩, ?_, fx.withScratch frame⟩
  rw [same]
  apply digest.after frame
  rw [h.dest]
  exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
