import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubReply

/-!
  # RV64 parser scratch and the public key spills

  The parser may write below its stack pointer and into its output.
  All these writes lie below the verifier guard. The saved words
  lie between that guard and the caller's stack pointer.

  Checked claims:
  * An admissible parser response preserves every verifier spill.
  * The complete verifier frame does not reach the checker or its guard.
  * Every nonvolatile argument needed after the call survives.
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
  {script signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

/-- The private stack extends from the fixture's stack bottom up
to the guard at offset 136 of the verifier frame. -/
def PubScratch (m heap : Memory) : Prop :=
  Framed m heap 0x7000 (pubFrame.toNat + 136 - 0x7000)

/-- All verifier writes lie below the checker's stack pointer. -/
def PubWrites (m heap : Memory) : Prop :=
  Framed m heap 0x7000 (deleteFrame.toNat - 0x7000)

/-- The verifier spill slots lie above all private service writes. -/
theorem PubScratch.saved (h : PubScratch m heap) (old : PubSaved r m) :
    PubSaved r heap := by
  unfold PubScratch Framed at h
  simpa (disch := exact away (by decide)) only [PubSaved, h] using old

/-- The scratch and output ranges of an SEC1 reply stop before the guard. -/
theorem PublicRequest.scratch (h : PublicRequest key s) (reply : PublicReply encode s t) :
    PubScratch s.mem t.mem := by
  obtain ⟨_, top, dst, _⟩ := h
  obtain ⟨_, _, _, post⟩ := reply
  intro a n gap
  apply post.frame
  · rw [top]
    exact gap.storeField 0 (pubFrame.toNat - 0x7000) (by decide)
  · rw [dst]
    exact gap.storeField 984 64 (by decide)

/-- Two consecutive calls using only this private space have the same bound. -/
theorem PubScratch.trans {out : Memory} (h : PubScratch m heap) (next : PubScratch heap out) :
    PubScratch m out :=
  fun a n gap => (next a n gap).trans (h a n gap)

/-- Combining the verifier spills with all private writes preserves
every caller byte at the checker's stack pointer and above. -/
theorem AtPubParse.writesBelow (h : AtPubParse key s v t) (after : PubScratch t.mem heap) :
    PubWrites s.mem heap := by
  intro a n gap
  refine (after _ _ (gap.storeField 0 (pubFrame.toNat + 136 - 0x7000) (by decide))).trans ?_
  rw [h.writes]
  exact pubSave_frame _ _ _ _ (gap.storeField 976 192 (by decide))

/-- A verifier call cannot change the process guard outside its private frame. -/
theorem PubWrites.guard (h : PubWrites m heap) (old : readLE m 0x6028 8 = 0xc0ffee) :
    readLE heap 0x6028 8 = 0xc0ffee :=
  (h _ _ (away (by decide))).trans old

/-- All three caller operands and both service addresses remain in saved registers. -/
theorem PubHeld.after {p : Nat → Word} (h : PubHeld r q) (keep : ParserKept q p) :
    PubHeld r p := by
  unfold ParserKept at keep
  simpa (disch := decide) only [PubHeld, PubLive, keep] using h

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Private verifier writes leave the linked text and static data unchanged. -/
theorem PubWrites.image (h : PubWrites m heap) (old : ScriptImage script m) :
    ScriptImage script heap := by
  intro p inside
  have lo : (0x7000 : Word).toNat = 28672 := rfl
  have hi : deleteFrame.toNat = 29840 := rfl
  unfold staticByte at inside
  simpa [word] using
    (Framed.byte h (a := p) (n := 1) (away (by omega)) (by decide : 0 < 1)).trans
      (by simpa [word] using old p inside)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
