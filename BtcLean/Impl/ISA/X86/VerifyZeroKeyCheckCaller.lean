import BtcLean.Impl.ISA.X86.VerifyItemHeader
import BtcLean.Impl.ISA.X86.VerifySavedPairCheckCaller
import BtcLean.Impl.ISA.X86.VerifyZeroKeySigCall

/-!
  # Caller data at an x86-64 CHECKSIG with an empty key

  The backup is optional and the signature may be empty. The empty
  key adds no allocation to the protected caller.

  Checked claims:
  * The reader and alternate stack survive the nested helper.
  * The four argument writes retain both return frames.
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

variable {hash signature : List UInt8} {array : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Span)
variable {flags : Script.Flags} {mid : Memory}

/-- The outer frames, reader allocation and alternate stack are
ready for both outcomes of a signature encoding check. -/
def ZeroKeyCheckCaller (flags : Script.Flags) (signature : List UInt8) (s : State) (m : Memory) :
    Prop :=
  ZeroKeyOriginal flags signature s m ∧
  Output.Header m (sp + 288#64) (reader 20) (reader 20) (reader 20 + 20) ∧
  readLE m (sp + 320#64) 8 = 0 ∧ readLE m (sp + 328#64) 8 = 0

/-- Retaining the nested call's exterior keeps both stacks, the
reader allocation and the original verifier and interpreter frames. -/
theorem ZeroKeyCheckCaller.after (h : ZeroKeyCheckCaller flags signature s m)
    (keep : CheckKeeps m heap) :
    ZeroKeyCheckCaller flags signature s heap := by
  refine ⟨h.1.after (fun a n ok => keep a n ok.1 ok.2.1), ?_⟩
  unfold CheckKeeps at keep
  simp (disch := first | exact reserved.low (held (by decide)) |
    exact separate (by decide) (by decide) (by decide)) only [Output.Header, keep]
  exact h.2

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The four argument writes and CALL retain the actual empty reader
and alternate stack alongside the selected P2SH copy. -/
theorem ZeroKeySigInvocation.locals (h : ZeroKeySigInvocation flags hash signature v u entry s) :
    ZeroKeyCheckCaller flags signature v s.mem := by
  obtain ⟨_, _, _, dispatch⟩ := h.start.via
  refine ⟨h.caller, ?_⟩
  rw [h.mem]
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [Output.Header, atCallRead]
  exact ⟨dispatch.empty, h.start.fields.alt⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
