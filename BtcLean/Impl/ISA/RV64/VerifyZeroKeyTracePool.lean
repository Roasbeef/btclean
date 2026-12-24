import BtcLean.Impl.ISA.RV64.VerifyZeroKeyTrace

/-!
  # Tracing reached library calls with the RV64 empty-key allocator

  Checked claims:
  * New, memmove, memset and sized delete each use their measured entry.
  * Empty growth checks all ordinary instructions around its two calls.
  * Main stack cleanup follows all payload deletes and the array release.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifyWitness (fill sp)
open Verify

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {s t : State} {keep : Word → Prop} {link top size ptr src dst : Word} {n : Nat}

/-- The checked prefix and continuation surround exactly one allocation. -/
theorem ZeroKeyTrace.alloc
    (h : Eval.Numeric.ViaNew permissions keep zeroKeyReply coreRV64OperatorNewBase
      link top size ptr s t) : ZeroKeyTrace s t := by
  obtain ⟨_, _, trace, pc, _, _, _, _, _, answer, _, _, after⟩ := h
  exact .trans (.block trace) (.trans (.pool (.inl pc) answer) (.block after))

/-- The checked bulk copy reaches the designated memmove entry. -/
theorem ZeroKeyTrace.move
    (h : Memmove.Via permissions keep zeroKeyReply 0x5300 link top src dst n s t) :
    ZeroKeyTrace s t := by
  obtain ⟨_, run, request, _, _, _, _, reply, _⟩ := h
  exact .trans (.block run) (.pool (.inr (.inr (.inr request.1))) reply)

/-- Every reached fill uses the same service on the original destination. -/
theorem ZeroKeyTrace.fills {items : List Word}
    (h : Memset.Via permissions fill zeroKeyReply items s t) : ZeroKeyTrace s t := by
  induction items generalizing s with
  | nil => exact .block h
  | cons d ds ih =>
    obtain ⟨_, _, run, req, _, reply, _, tail⟩ := h
    exact .trans (.block run) (.trans (.pool (.inr (.inr (.inl req.1))) reply) (ih tail))

/-- Inserting a null vector grows the array and releases its old storage. -/
theorem ZeroKeyTrace.grow
    (h : StackCopy.NullGrowth permissions keep zeroKeyReply (coreRV64EvalScriptBase + -0x4b752)
      top src dst n s t) : ZeroKeyTrace s t := by
  obtain ⟨_, _, _, ⟨_, alloc, run, _⟩, ⟨_, req, reply, _⟩, last, _, step⟩ := h
  exact .trans (.alloc alloc) (.trans (.block (run.trans req.1))
    (.trans (.pool (.inr (.inl req.2.1)) reply) (.block (last.tail step))))

/-- A verifier delete consists of its checked request and measured response. -/
theorem ZeroKeyTrace.delete
    (h : ViaDelete permissions keep zeroKeyReply coreRV64VerifyScriptBase sp link ptr size s t) :
    ZeroKeyTrace s t := by
  obtain ⟨_, req, reply, _⟩ := h
  exact .trans (.block req.1) (.pool (.inr (.inl req.2.1.1)) reply)

/-- The linked destructor visits every non-null payload and deletes the array. -/
theorem ZeroKeyTrace.stack {items : StackItems.Items}
    (h : StackDeleted permissions keep zeroKeyReply coreRV64VerifyScriptBase sp ptr n items s t) :
    ZeroKeyTrace s t := by
  induction items generalizing s with
  | nil => exact .delete h
  | cons item rest ih =>
    obtain ⟨_, one, tail⟩ := h
    exact .trans (.delete one) (ih tail)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
