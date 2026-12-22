import BtcLean.Impl.ISA.X86.VerifyNullSignaturePassed

/-!
  # The x86-64 key check after the empty signature

  Checked claims:
  * The second checked call passes the original key address and consensus flags.
  * The guard and return address restore the enclosing EvalCheckSig frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Eval.Consensus (argument)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8}
  {origin start t done last target before checked entry out final first
    s u v w z sigEntry signed keyEntry middle result : State}
  {m heap : Memory} {array : Word}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The signature checker returns one and EvalCheckSig calls the
public-key encoding checker on the second slot of the same array. -/
theorem NullSignaturePassed.callKey
    (run : NullSignaturePassed flags array s t)
    (h : NullEncodingReady flags hash key array last out s) (size : hash.length = 20) :
    ∃ u, EncodingInvocation flags coreAMD64CheckPubKeyEncodingBase
      (coreAMD64EvalCheckSigBase + 685) (array + 24) t u ∧
      u.regs 2 = helperSP + 44 ∧ u.regs 1 = registers 9 := by
  have slot := h.args.2.1
  have check := h.source.checkSigCode size
  have ex := executable (a := coreAMD64EvalCheckSigBase) (n := coreAMD64EvalCheckSig.size)
    (by decide) (by decide +kernel)
  obtain ⟨_, u, path, pc, tls, mem, top, pub, mask, version, status, kept⟩ :=
    Eval.Consensus.publicKeyCall (fs := t.fsBase) (f := t.flags)
      (Eval.preserve run.trace check ex) ex run.frame.1 (writable (by decide) (by decide))
      ((run.kept 13 (by decide)).trans h.args.2.2.1) run.ok
  rw [← run.pc] at path
  have trace : CheckedTrace permissions t u := path
  exact ⟨u, ⟨trace, pc, mem, ⟨top, tls.trans run.frame.2.1, trace.direction.trans run.frame.2.2⟩,
    ⟨pub.trans ((run.kept 12 (by decide)).trans slot), mask⟩, kept⟩,
    version, status.trans ((run.kept 14 (by decide)).trans h.args.2.2.2)⟩

/-- The consensus masks skip both policy checks. The second RET
reaches EvalCheckSig at offset 685 with EAX equal to one. -/
theorem NullSignaturePassed.checkKey
    (run : NullSignaturePassed flags array s signed)
    (h : NullEncodingReady flags hash key array last out s) (size : hash.length = 20) :
    ∃ result, KeyEncoded flags array signed result := by
  have image := (h.source.encoding size).2
  obtain ⟨keyEntry, call, version, status⟩ := run.callKey h size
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
