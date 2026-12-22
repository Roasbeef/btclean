import BtcLean.Impl.ISA.X86.VerifySavedPairHeader

/-!
  # The interpreter data used after the signature helper

  A failed encoding check still needs the original reader
  allocation and both empty alternate-stack slots. We retain
  those in the same memory as the optional P2SH stack and
  the verifier return frame.

  Checked claims:
  * The handler supplies these fields at the actual EvalChecksig call.
  * The copy loop and all header insertions keep these reads intact.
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
def CheckCaller (flags : Script.Flags) (signature key : List UInt8) (s : State) (m : Memory) :
    Prop :=
  Original flags signature key s m ∧
  Output.Header m (sp + 288#64) (reader 20) (reader 20) (reader 20 + 20) ∧
  readLE m (sp + 320#64) 8 = 0 ∧ readLE m (sp + 328#64) 8 = 0

/-- All low caller reads and the backup are protected outside
the interpreter's nested call space. -/
def CheckKeeps (m heap : Memory) : Prop :=
  ∀ a n, Span reserved a n → DisjointRead (scratchAt (sp - 8)) 4104 a n →
    readLE heap a n = readLE m a n

/-- Successive helper calls preserve the same protected reads. -/
theorem CheckKeeps.trans (h : CheckKeeps m mid) (next : CheckKeeps mid heap) :
    CheckKeeps m heap := fun a n span gap => (next a n span gap).trans (h a n span gap)

/-- Retaining the nested call's exterior keeps both stacks, the
reader allocation and the original verifier and interpreter frames. -/
theorem CheckCaller.after (h : CheckCaller flags signature key s m) (keep : CheckKeeps m heap) :
    CheckCaller flags signature key s heap := by
  refine ⟨h.1.after (fun a n ok => keep a n ok.1 ok.2.1), ?_⟩
  unfold CheckKeeps at keep
  simp (disch := first | exact reserved.low (held (by decide)) |
    exact separate (by decide) (by decide) (by decide)) only [Output.Header, keep]
  exact h.2

/-- The 184-byte local frame and nested link protect the original caller. -/
theorem CopyPath.keeps (path : CopyPath s t) : CheckKeeps s.mem t.mem :=
  fun _ _ _ gap => path.frame _ _ (gap.storeField 3872 192 (by decide))

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The four argument writes and CALL retain the actual empty reader
and alternate stack alongside the selected P2SH copy. -/
theorem SigInvocation.locals (h : SigInvocation flags hash signature key ptr address v u entry s) :
    CheckCaller flags signature key v s.mem := by
  obtain ⟨_, _, _, dispatch⟩ := h.start.via
  refine ⟨h.caller, ?_⟩
  rw [h.mem]
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [Output.Header, atCallRead]
  exact ⟨dispatch.empty, h.start.fields.alt⟩

/-- All three header branches preserve the caller fields from
EvalChecksig entry through the common capacity check. -/
theorem SignatureHeader.keeps
    (h : SignatureHeader hash signature key array ptr address s t z out y)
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
