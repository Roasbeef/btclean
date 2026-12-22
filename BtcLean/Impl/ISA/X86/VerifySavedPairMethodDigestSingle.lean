import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDigestOperands

/-!
  # The checked missing-output SINGLE return on the flagged path

  When the selected input has no corresponding output, the linked
  routine loads its constant instead of invoking the writer. The exit
  starts at the branch itself, so no service response is needed.

  Checked claims:
  * The two constant loads and stores yield the independent special digest.
  * The linked hash entry reaches its own return to the checker.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open Eval.LegacyHash (AtChoice destination)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word}
  {flags : Script.Flags} {origin target u t d y : State}
  {tx : Tx} {i : Nat} {coin : Coin} {method : UInt8}

open Eval.LegacyHash (oneStore oneStore_frame)

/-- The checker receives the actual special digest after both linked
loads and stores, a guard check, six pops and a checked RET. -/
theorem MethodDecision.returnOne
    (h : MethodDecision flags tx i coin hash signature key ptr address method origin target u t d)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (shape : Spend.HasKeyShape key) (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i) :
    ∃ y, MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d d y := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, call⟩ := h.entry.reached.path
  have data := h.memory size bound
  obtain ⟨image, read⟩ := data.source.legacyOne size
  have special : AtChoice permissions coreAMD64SignatureHashBase hashSP t i method d 2143 := by
    simpa [destination, single, missing] using h.choice
  have output : t.regs 7 = checkerSP + 48 := call.call.buffers.1
  have tls : t.fsBase = 0x6000 := call.args.2.2.2.1
  obtain ⟨y, ret, mem, bytes⟩ :=
    special.returnOne h.entry.text.1 h.entry.text.2 call.call.stack.1
      (by rw [call.call.stack.2.1]; decide)
      (readable (by decide)) (by rw [tls]; exact readable (by decide)) image read
      (by rw [output]; exact writable (by decide) (by decide))
      (by rw [output]; exact separate (by decide) (by decide) (by decide))
      (by rw [output, tls]; exact separate (by decide) (by decide) (by decide))
      (by rw [tls]; exact separate (by decide) (by decide) (by decide))
  rw [output] at mem
  have frame : Scan.Framed d.mem y.mem (checkerSP + 48) 32 := mem.symm ▸ oneStore_frame _ _
  have changes : DigestChanges d.mem y.mem := fun a n _ gap => frame a n gap
  refine ⟨y, h.finish ret changes size bound shape ?_⟩
  rw [Script.Sighash.legacy_single_bug _ _ single missing]
  exact ShaReply.reads (by rw [Script.Sighash.one_bytes]; rfl)
    (by rw [Script.Sighash.one_bytes]; decide) bytes

/-- When the decision is also the start of the epilogue, all instructions
from the hash entry through the final RET form a finite checked return. -/
theorem MethodDigest.returns
    (h : MethodDigest flags tx i coin hash signature key ptr address method
      origin target u t d d y) :
    t.pc = coreAMD64SignatureHashBase ∧ Returns permissions t (· = y) :=
  ⟨h.decision.entry.pc, Returns.prepend h.decision.choice.path h.restored.path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
