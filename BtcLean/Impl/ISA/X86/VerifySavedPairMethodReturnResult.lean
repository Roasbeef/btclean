import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDelete

/-!
  # Restoring the flagged helper after the checker returns

  Use the writer's full scratch interval even on the short path.
  The original checker saves lie above it, and both digest paths
  keep the same saved link into EvalChecksig.

  Checked claims:
  * The checker consumes the original return link at +716.
  * The six saved registers, operands and conditional backup survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d r y z req entry back : State}
  {tx : Tx} {i : Nat} {coin : Coin} {ok : Bool}

/-- The verifier's result reaches the checker delete call, whose
response resumes at the exact link consumed by the checked epilogue. -/
def AfterVerification (signature key : List UInt8) (ptr address : Word) (z back : State) : Prop :=
  ∃ req, SignatureDelete signature key ptr address (Core.SequencePool.headers 4) z req ∧
    Returns permissions (VerifyWitness.resume req 0) (· = back)

/-- The completed checker restores the original flags and register
file, with the actual Boolean and both inputs ready in the helper. -/
structure ReturnedMethod [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature key : List UInt8) (ptr address : Word) (origin target u z back : State)
    (ok : Bool) : Prop where
  /-- The checked call and return start at the verifier's resume site. -/
  path : AfterVerification signature key ptr address z back
  /-- The reached checker and its saved inputs have the same caller. -/
  preserved : ∃ result entry,
    MethodRoute flags hash signature key ptr address origin target u result entry ∧
    CheckerChanges (some (AfterVerification signature key ptr address)) entry back.mem true ∧
    ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → back.regs j = entry.regs j
  /-- The method returns its zero-extended Boolean to the helper. -/
  result : back.pc = coreAMD64EvalCheckSigBase + 716 ∧ back.regs 0 = if ok then 1 else 0
  /-- The helper retains its stack, guard base and direction. -/
  frame : back.regs 4 = helperSP ∧ back.fsBase = 0x6000 ∧ back.directionFlag = false
  /-- The successful encoding check remains recorded in the helper. -/
  success : readLE back.mem (helperSP + 8) 1 = 1
  /-- The active script, original operands and their slots survive. -/
  memory : CheckerData hash signature key (Core.SequencePool.headers 4) ptr address back.mem true
  /-- The original caller and any saved backup survive the nested work. -/
  caller : CheckCaller flags signature key origin back.mem

/-- Either verifier byte survives deletion and the checker's return
through the original virtual call link with its six registers restored. -/
theorem MethodDigest.resultReturn
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d r y)
    (returned : VerifierResult y z ok) (size : hash.length = 20)
    (bound : signature.length ≤ 520) (good : Spend.HasKeyShape key) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    ∃ back, ReturnedMethod flags hash signature key ptr address origin target u z back ok := by
  intro supplied
  obtain ⟨result, entry, start, _, read⟩ := h.decision.entry.reached.frame good
  obtain ⟨req, release⟩ := h.deleteResult returned size
  let q := VerifyWitness.resume req 0
  obtain ⟨pc, _, bp, fs, df, byte, frame⟩ := release.returns returned
  have changes : CheckerChanges (some (AfterVerification signature key ptr address))
      entry q.mem true := by
    intro a k area gap
    have base := CheckerGap.base gap
    rw [show readLE q.mem a k = readLE z.mem a k from
        frame a k (base.storeField 1016 24 (by decide)),
      returned.frame a k (base.storeField 0 1024 (by decide)),
      h.decision.frame h.changes a k (gap.storeField 0 5112 (by decide))]
    exact read a k area (base.storeField 1000 176 (by decide))
  have data : CheckerData hash signature key (Core.SequencePool.headers 4) ptr address
      q.mem true := by
    apply h.memory.belowHelper _ size bound
    intro a k gap
    rw [show readLE q.mem a k = readLE z.mem a k from
        frame a k (gap.storeField 3648 24 (by decide)),
      returned.frame a k (gap.storeField 2632 1024 (by decide))]
  have caller := (h.retained returned.frame).1.belowWriter
    (fun _ _ gap => frame _ _ (gap.storeField 5024 24 (by decide)))
  have ⟨_, _, _, _, gate, _⟩ := start
  obtain ⟨link, encoded, guard, r3, r12, r13, r14, r15, r5⟩ := changes.saved gate.call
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
  refine ⟨back, ⟨req, release, before, back, trace.trans steps, decoded, ret, rfl⟩,
    ⟨result, entry, start, kept.symm ▸ changes, ?_⟩, ⟨site.trans link, value.trans stored⟩,
    ⟨rsp, thread.trans seg, through.direction.trans df⟩,
    by rw [kept]; exact encoded, kept.symm ▸ data, kept.symm ▸ caller⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bx.trans r3
  · exact fp.trans r5
  · exact a12.trans r12
  · exact a13.trans r13
  · exact a14.trans r14
  · exact a15.trans r15

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
