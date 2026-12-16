import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubCompactRequest

/-!
  # The RV64 compact parser preserves the DER call

  The signature destination lies between the parsed public key and
  the verifier guard. The compact service may change private scratch
  and the destination but cannot change any DER spill.

  Checked claims:
  * Both the temporary frame and the output fit below the verifier guard.
  * The compact service preserves every spill and saved operand.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

open Core.SequencePool (signatureBuffer)
variable {a b c out : State}

/-- A DER invocation may change the stack below the verifier and
the local signature object. Every other read is preserved. -/
def DerWrites (m heap : Memory) : Prop :=
  ∀ p n, DisjointRead 0x7000 (pubFrame.toNat - 0x7000) p n →
    DisjointRead sigObject 64 p n → readLE heap p n = readLE m p n

/-- Two successive writes within these ranges have the same bound. -/
theorem DerWrites.trans {out : Memory} (h : DerWrites m heap) (next : DerWrites heap out) :
    DerWrites m out :=
  fun p n gap dst => (next p n gap dst).trans (h p n gap dst)

/-- The entire DER call lies inside the verifier's scratch and objects. -/
theorem DerWrites.scratch (h : DerWrites m heap) : PubScratch m heap :=
  fun _ _ gap => h _ _ (gap.storeField 0 (pubFrame.toNat - 0x7000) (by decide))
    (gap.storeField 1048 64 (by decide))

/-- The spills and temporary stores do not touch the verifier frame. -/
theorem AtCompact.frame (h : AtCompact a b) : DerWrites a.mem b.mem := by
  rw [h.writes]
  exact fun _ _ gap _ => derSave_frame _ _ _ _ (gap.storeField 816 160 (by decide))

/-- A compact parser reply cannot modify the caller's public key object. -/
theorem ParserReply.derWrites (h : ParserReply b c code output)
    (top : b.regs 2 = derFrame) (dst : b.regs 11 = sigObject) :
    DerWrites b.mem c.mem := by
  intro p n gap target
  apply h.frame
  · rw [top]
    exact gap.storeField 0 (derFrame.toNat - 0x7000) (by decide)
  · rw [dst]
    exact target

/-- All saved words, including the guard, survive the compact call. -/
theorem ParserReply.derSaved (h : ParserReply b c code output)
    (top : b.regs 2 = derFrame) (dst : b.regs 11 = sigObject)
    (old : DerSaved r b.mem) : DerSaved r c.mem := by
  have frame := h.frame
  rw [top, dst] at frame
  simpa (disch := exact away (by decide)) only [DerSaved, frame] using old

/-- The DER operands, stack pointer and live registers survive a service call. -/
theorem CompactHeld.after {p : Nat → Word} (h : CompactHeld r q) (keep : ParserKept q p) :
    CompactHeld r p := by
  unfold ParserKept at keep
  simpa (disch := decide) only [CompactHeld, DerLive, keep] using h

/-- Every admitted reply at the reached initializer restores the length
test with the original operands and the full set of saved words. -/
theorem AtCompact.resumed (h : AtCompact a b) (reply : CompactReply b c) :
    c.pc = coreRV64ParseDerLaxBase + 82 ∧ CompactHeld a.regs c.regs ∧
      DerSaved a.regs c.mem ∧ DerWrites a.mem c.mem ∧
      ShaReply.argument c.mem sigObject 64 = zero := by
  have post := reply.answer
  obtain ⟨_, link, _, dst, _, held⟩ := h.entry
  have top := held.1.1
  have old : DerSaved a.regs b.mem := by rw [h.writes]; exact derSave_words _ _
  refine ⟨post.link.trans link, held.after post.kept, post.derSaved top dst old,
    h.frame.trans (post.derWrites top dst), ?_⟩
  rw [← dst]
  exact ShaReply.reads rfl (by decide) post.object.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
