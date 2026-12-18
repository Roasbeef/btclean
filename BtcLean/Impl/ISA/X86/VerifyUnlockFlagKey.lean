import BtcLean.Impl.ISA.X86.VerifyUnlockFlagSignature
import BtcLean.Impl.ISA.X86.EvalConsensusPolicy

/-!
  # Encoding checks on both live P2PKH operands

  After success of the consensus signature check, the public
  key helper reads the same verification word. Both additional
  policy tests are clear for every consensus word.

  Checked claims:
  * A successful signature encoding check calls the linked key helper and returns at +685.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

/-- Signature success enters the real public-key check with the
second vector, base-version address and the original status pointer. -/
theorem EncodingReturned.callKey
    (run : EncodingReturned flags signature ptr array s t)
    (h : EncodingInput flags signature key array ptr address s)
    (yes : encodingAccepted flags signature = true) (slot : s.regs 12 = array + 24) :
    ∃ u, EncodingInvocation flags coreAMD64CheckPubKeyEncodingBase
      (coreAMD64EvalCheckSigBase + 685) (array + 24) t u ∧
      u.regs 2 = helperSP + 44 ∧ u.regs 1 = registers 9 := by
  have ex := executable (a := coreAMD64EvalCheckSigBase) (n := coreAMD64EvalCheckSig.size)
    (by decide) (by decide +kernel)
  obtain ⟨_, u, path, pc, tls, mem, top, pub, mask, version, status, kept⟩ :=
    Eval.Consensus.publicKeyCall (fs := t.fsBase) (f := t.flags)
      (Eval.preserve run.trace h.check ex) ex run.frame.1 (writable (by decide) (by decide))
      ((run.kept 13 (by decide)).trans h.mask) (by rw [run.value, yes]; rfl)
  rw [← run.pc] at path
  have trace : CheckedTrace permissions t u := path
  exact ⟨u, ⟨trace, pc, mem, ⟨top, tls.trans run.frame.2.1, trace.direction.trans run.frame.2.2⟩,
    ⟨pub.trans ((run.kept 12 (by decide)).trans slot), mask⟩, kept⟩,
    version, status.trans ((run.kept 14 (by decide)).trans h.status)⟩

/-- The second checked encoding call returns true on the same flags
and preserves the caller's six saved registers and both slots. -/
structure KeyEncoded (flags : Script.Flags) (array : Word) (s t : State) : Prop where
  /-- The call uses the measured public-key slot and real pushed link. -/
  path : ∃ u, EncodingInvocation flags coreAMD64CheckPubKeyEncodingBase
    (coreAMD64EvalCheckSigBase + 685) (array + 24) s u ∧
    u.regs 2 = helperSP + 44 ∧ u.regs 1 = registers 9 ∧ Returns permissions u (· = t)
  /-- The checked finite path includes that call and its actual RET. -/
  trace : CheckedTrace permissions s t
  /-- The checked link takes the caller back to the encoding success test. -/
  pc : t.pc = coreAMD64EvalCheckSigBase + 685
  /-- EAX returns true. -/
  ok : t.regs 0 = 1
  /-- The stack, TLS and direction are restored. -/
  frame : t.regs 4 = helperSP ∧ t.fsBase = 0x6000 ∧ t.directionFlag = false
  /-- All writes fit in the nested helper interval. -/
  reads : Scan.Framed s.mem t.mem findSP 192
  /-- Saved registers agree with the original caller. -/
  kept : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → t.regs j = s.regs j

/-- The same two-slot caller reaches +685 through the measured
key argument and successful checked key return. -/
theorem EncodingReturned.checkKey
    (run : EncodingReturned flags signature ptr array s signed)
    (h : EncodingInput flags signature key array ptr address s)
    (yes : encodingAccepted flags signature = true) (slot : s.regs 12 = array + 24)
    (image : Mapped coreAMD64CheckPubKeyEncodingBase coreAMD64CheckPubKeyEncoding s.mem) :
    ∃ result, KeyEncoded flags array signed result := by
  obtain ⟨keyEntry, call, version, status⟩ := run.callKey h yes slot
  let frame : Word := helperSP - 32
  have ex : UserSpan permissions.executable coreAMD64CheckPubKeyEncodingBase
      coreAMD64CheckPubKeyEncoding.size := executable (by decide) (by decide +kernel)
  have code := Eval.preserve (run.trace.trans call.trace) image ex
  obtain ⟨_, middle, path, pc, fs, mem, top, ok, keep⟩ :=
    Eval.Consensus.keyFlags (sp := frame) (f := keyEntry.flags) (fs := keyEntry.fsBase)
      code ex (by rw [call.frame.1]; unfold frame; decide) call.args.2
      (by rw [call.frame.2.1]; exact readable (by decide)) (writable (by decide) (by decide))
  rw [VectorFrame.addZero, ← call.entry] at path
  have trace : CheckedTrace permissions keyEntry middle := path
  have seg := fs.trans call.frame.2.1
  have changes : Scan.Framed signed.mem middle.mem findSP 192 := by
    intro a k gap
    have low : DisjointRead (frame + 8) 8 a k := gap.storeField 168 8 (by decide)
    have hi : DisjointRead (helperSP - 8) 8 a k := gap.storeField 184 8 (by decide)
    rw [mem, low.read_store, call.mem, hi.read_store]
  have canary : readLE middle.mem (frame + 8) 8 =
      readLE middle.mem (middle.fsBase + 40) 8 := by
    rw [seg, changes (0x6000 + 40) 8 (separate (by decide) (by decide) (by decide)),
      mem, call.frame.2.1, Scan.read_eight, call.mem,
      DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
  have link : readLE middle.mem (frame + 24) 8 = coreAMD64EvalCheckSigBase + 685 := by
    rw [mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide)), call.mem]
    exact Scan.read_eight _ _ _
  obtain ⟨before, result, steps, decoded, ret, target, same, tls, rsp, ax, preserved⟩ :=
    Eval.Encoding.keyReturn (f := middle.flags) (Eval.preserve trace code ex) ex top ok
      (readable (by decide)) (by rw [seg]; exact readable (by decide))
      canary (by rw [link]; decide)
  rw [← pc] at steps
  have full : CheckedTrace permissions signed result :=
    call.trace.trans (trace.trans (steps.tail ret))
  exact ⟨result, ⟨keyEntry, call, version, status, before, result,
      trace.trans steps, decoded, ret, rfl⟩, full, target.trans link, ax,
    ⟨by rw [rsp]; unfold frame; decide, tls.trans seg, full.direction.trans run.frame.2.2⟩,
    by rw [same]; exact changes,
    fun j hj => (preserved j hj).trans ((keep j hj).trans (call.saved j hj))⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
