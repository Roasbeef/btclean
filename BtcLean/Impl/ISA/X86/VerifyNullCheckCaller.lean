import BtcLean.Impl.ISA.X86.VerifyNullHeader
import BtcLean.Impl.ISA.X86.VerifySavedPairCheckCaller

/-!
  # The original checker and reader during marker construction

  The caller retains a null signature and a separately allocated public key.

  Checked claims:
  * The linked CALL, builder header and width check preserve the original caller.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.CheckSig

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Span)
variable {flags : Script.Flags} {mid : Memory}

/-- The outer frames, reader allocation and alternate stack are
ready for both outcomes of a signature encoding check. -/
def NullCheckCaller (flags : Script.Flags) (key : List UInt8) (s : State) (m : Memory) :
    Prop :=
  NullOriginal flags key s m ∧
  Output.Header m (sp + 288#64) (reader 20) (reader 20) (reader 20 + 20) ∧
  readLE m (sp + 320#64) 8 = 0 ∧ readLE m (sp + 328#64) 8 = 0

/-- Retaining the nested call's exterior keeps both stacks, the
reader allocation and the original verifier and interpreter frames. -/
theorem NullCheckCaller.after (h : NullCheckCaller flags key s m) (keep : CheckKeeps m heap) :
    NullCheckCaller flags key s heap := by
  refine ⟨h.1.after (fun a n ok => keep a n ok.1 ok.2.1), ?_⟩
  unfold CheckKeeps at keep
  simp (disch := first | exact reserved.low (held (by decide)) |
    exact separate (by decide) (by decide) (by decide)) only [Output.Header, keep]
  exact h.2

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The four argument writes and CALL retain the actual empty reader
and alternate stack alongside the selected P2SH copy. -/
theorem NullSigInvocation.locals (h : NullSigInvocation flags hash key v u entry s) :
    NullCheckCaller flags key v s.mem := by
  obtain ⟨_, _, _, dispatch⟩ := h.start.via
  refine ⟨h.caller, ?_⟩
  rw [h.mem]
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [Output.Header, atCallRead]
  exact ⟨dispatch.empty, h.start.fields.alt⟩

/-- The selected header operations preserve the caller fields from
EvalChecksig entry through the common capacity check. -/
theorem VectorSignatureHeader.keeps
    (h : VectorSignatureHeader hash signature key array ptr address s t z out y)
    (cap : AtCapacity signature ptr y x) : CheckKeeps s.mem x.mem := by
  apply h.marker.start.start.path.keeps.trans
  intro a k _ gap
  have stack := gap.storeField 3728 152 (by decide)
  have dest := gap.storeField 3960 32 (by decide)
  have insert := gap.storeField 3728 80 (by decide)
  have move := gap.storeField 3728 64 (by decide)
  rw [cap.mem, h.ready.frame _ _ insert dest, h.marker.returned.frame _ _ move dest]
  exact h.marker.start.called.kept (stack.storeField 72 72 (by decide))
    (stack.storeField 64 8 (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
