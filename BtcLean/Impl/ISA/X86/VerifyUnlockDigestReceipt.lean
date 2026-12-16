import BtcLean.Impl.ISA.X86.VerifyUnlockDigestEntry

/-!
  # The existing Finalize reply at both SignatureHash calls

    Finalize consumes the reached chaining state, count and buffered
  bytes. Its declared model updates the context and installs 32 bytes
  at the caller's destination before the scratch reply.

  Checked claims:
  * Every supplied scratch choice yields a reply at the actual link.
  * The caller can read exactly the SHA digest of the prior receiver contents.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {tag script lock method : Memory}

/-- The existing Finalize model replies to one checked call and
preserves the caller's state outside the three write intervals. -/
structure DigestReceipt (bytes : List UInt8) (link : Word) (scratch : Memory)
    (call out : State) : Prop where
  /-- The linked entry has both operands and all required permissions. -/
  entry : DigestEntry call link
  /-- Its receiver holds the actual previous input. -/
  prior : Core.Sha.Buffered call.mem writerContext bytes
  /-- The admitted reply uses that same memory and the supplied scratch. -/
  reply : finalizeReply scratch call = some out
  /-- Execution returns to the saved link. -/
  pc : out.pc = link
  /-- The two saved pointers and the stack return intact. -/
  regs : DigestRegs out
  /-- The checker result holds exactly the digest of the prior receiver. -/
  digest : DigestAt out.mem digestBuffer bytes
  /-- All other live intervals are preserved. -/
  frame : DigestWrites call.mem out.mem

/-- The bytes read by the next operation are the entire SHA-256
digest in address order. -/
theorem DigestAt.argument (h : DigestAt m ptr bytes) :
    ShaReply.argument m ptr 32 = Sha256.sha256 bytes :=
  ShaReply.reads (by rw [Sha256.sha256_length]; rfl)
    (by rw [Sha256.sha256_length]; decide) h

/-- The admitted Finalize reply exists for every scratch memory. It
returns the current receiver's SHA-256 digest to the actual address in RSI. -/
theorem DigestEntry.finalize (h : DigestEntry call link)
    (prior : Core.Sha.Buffered call.mem writerContext bytes) (scratch : Memory) :
    ∃ out, DigestReceipt bytes link scratch call out := by
  let heap := Core.Sha.finalize call.mem (call.regs 7) (call.regs 6)
  let out := hashReturn call 0 heap scratch
  obtain ⟨top, _, _, slot, _⟩ := h.stack
  obtain ⟨dst, _, away, low⟩ := h.destination
  have ctx := h.receiver.1
  have data : DigestAt heap (call.regs 6) bytes := by
    rw [← ctx] at prior
    exact prior.digest away
  have frame : Scan.Framed heap out.mem (scratchAt (call.regs 4)) 4096 :=
    scratchFrame heap scratch (call.regs 4)
  refine ⟨out, h, prior, by rw [finalizeReply, ite_eq_left h.text.1], slot, ⟨?_,
    h.kept.1, h.kept.2, h.thread.1, (VerifyWitness.resume_direction call 0).1⟩, ?_, ?_⟩
  · change call.regs 4 + 8 = hashSP
    rw [top]
    rfl
  · rw [← dst]
    exact data.after frame (by simpa using low.storeField 0 4096 (by decide))
  intro a n below context buffer
  rw [top] at frame
  refine (frame _ _ (by simpa using below.storeField 0 4096 (by decide))).trans ?_
  unfold heap
  rw [ctx, dst]
  exact Core.Sha.finalizeRead context buffer

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
