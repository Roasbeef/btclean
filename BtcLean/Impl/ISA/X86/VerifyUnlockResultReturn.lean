import BtcLean.Impl.ISA.X86.VerifyUnlockResultDelete

/-!
  # Returning the checked signature result to the x86-64 helper

  The service response preserves all saved words. The checker
  reloads the saved byte, consumes the same link as the earlier
  indirect call and restores the helper's six nonvolatile registers.

  Checked claims:
  * The checker returns the exact byte in a zero-extended register at +716.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {epilogue : Option State}

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {v u entry z back t d y q req : State} {ok : Bool}
  {tx : Tx} {i : Nat} {coin : Coin} {method : UInt8}

/-- A checked copying path reaches the precise sized-delete request
and the actual pool response starts the final return to the helper. -/
def ResultCopy [supplied : Core.CallerMemory (BitVec 64)]
    (hash signature key : List UInt8) (ptr address array : Word)
    (method : UInt8) (v u t z entry back : State) : Prop :=
  CopiedHashCall hash signature key ptr address array method v u entry t ∧
    ∃ req, SignatureDelete signature key ptr address array z req ∧
      Returns permissions (VerifyWitness.resume req 0) (· = back)

/-- The actual verifier Boolean survives sized delete and reaches the
helper at +716, with its original inputs, guard and registers intact. -/
theorem LegacyHashReturn.resultReturn
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v u t d y epilogue)
    (returned : VerifierResult y z ok) (size : hash.length = 20)
    (bound : signature.length ≤ 520) (good : Spend.HasKeyShape key) :
    letI := Core.Legacy.caller tx i coin
    ∃ entry back, KeyReturned hash signature key ptr address array v u entry back
      (some (ResultCopy hash signature key ptr address array method v u t z))
        ok epilogue.isSome := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨entry, start⟩ := h.decision.entry.reached.path
  obtain ⟨req, release⟩ := h.deleteResult returned size
  let q := VerifyWitness.resume req 0
  obtain ⟨pc, _, bp, fs, df, byte, frame⟩ := release.returns returned
  have changes : CheckerChanges
      (some (ResultCopy hash signature key ptr address array method v u t z)) entry q.mem
        epilogue.isSome := by
    intro a k area gap
    have base := CheckerGap.base gap
    rw [show readLE q.mem a k = readLE z.mem a k from
        frame a k (base.storeField 1016 24 (by decide)),
      returned.frame a k (base.storeField 0 1024 (by decide))]
    exact h.saved start good a k area gap
  have data : CheckerData hash signature key array ptr address q.mem
      epilogue.isSome := by
    apply h.memory.belowHelper _ size bound
    intro a k gap
    rw [show readLE q.mem a k = readLE z.mem a k from
        frame a k (gap.storeField 3648 24 (by decide)),
      returned.frame a k (gap.storeField 2632 1024 (by decide))]
  obtain ⟨_, _, _, _, _, copied, _⟩ := id start
  obtain ⟨_, _, call⟩ := copied.start.path
  obtain ⟨link, encoded, guard, r3, r12, r13, r14, r15, r5⟩ := changes.saved call
  have code := (data.source.checker size).2.2.2
  have ex : UserSpan permissions.executable coreAMD64CheckECDSASignatureBase
      coreAMD64CheckECDSASignature.size := executable (by decide) (by decide +kernel)
  obtain ⟨_, a, path, next, tls, mem, stored, rbp⟩ :=
    Eval.Checker.disposedStatus (f := q.flags) (fs := q.fsBase) code ex bp
      (readable (by decide)) byte
  rw [← pc] at path
  have trace : CheckedTrace permissions q a := path
  have seg := tls.trans fs
  have resumed := Eval.Checker.finish (f := a.flags) (fs := a.fsBase)
    (Eval.preserve trace code ex) ex (rbp.trans bp) (readable (by decide))
    (by rw [seg]; exact readable (by decide))
    (by rw [mem, seg]; exact guard) (by rw [mem, link]; decide)
  rw [← next] at resumed
  obtain ⟨before, back, steps, decoded, ret, site, same, thread, rsp, value,
    bx, a12, a13, a14, a15, fp, _⟩ := resumed
  have through : CheckedTrace permissions q back := trace.trans (steps.tail ret)
  have kept := same.trans mem
  rw [mem] at site bx a12 a13 a14 a15 fp
  refine ⟨entry, back, copied.start, ⟨start, req, release, before, back,
    trace.trans steps, decoded, ret, rfl⟩, ⟨site.trans link, value.trans stored⟩,
    kept.symm ▸ changes, ⟨rsp, thread.trans seg, through.direction.trans df⟩,
    ?_, by rw [kept]; exact encoded, kept.symm ▸ data⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bx.trans r3
  · exact fp.trans r5
  · exact a12.trans r12
  · exact a13.trans r13
  · exact a14.trans r14
  · exact a15.trans r15

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
