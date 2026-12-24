import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubRelease
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerPreserved
import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultState

/-!
  # Memory across a full RV64 signature checker call

  The hash and verifier use more stack than the early key check.
  Account for both frames, the copy of the signature and the byte
  that communicates the result to the caller.

  Checked claims:
  * Each write before the result store lies in the stack or signature allocation.
  * The returned helper reconstructs the live interpreter at the decision byte.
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
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (signatureBuffer headers reader)
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Verify (child)

variable {a b c out x y z : State} {n : Nat}

/-- The helper may use the fixture's scratch below the interpreter,
and the reused allocation for the signature pattern and copy. -/
def FullReads (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead 0x7000 1632 a k → DisjointRead signatureBuffer 784 a k →
    readLE heap a k = readLE m a k

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Both call sites lead to one preserved frame from the original
helper entry through the return of signature verification. -/
theorem AtChecker.fullReads {method : UInt8}
    (h : AtChecker hash signature key ptr address array s t w)
    (grant : CheckerAllocated hash signature key ptr address array t.regs w a)
    (copy : CheckerTransferred hash signature key ptr address array t.regs w.regs a b)
    (call : AtSignatureHash hash signature key ptr address array t.regs w.regs method b c)
    (post : HashPost c x digest) (frame : PubWrites x.mem y.mem)
    (unchanged : out.mem = y.mem) (restore : GetOp.Restored w.regs out.regs)
    (bound : signature.length ≤ 520) :
    VectorAtSigCall hash signature key ptr address array s t ∧
      FullReads t.mem out.mem ∧ GlobalRegs t.regs out.regs := by
  obtain ⟨_, _, entry, enc, _, mem, fixed⟩ := h.path
  obtain ⟨origin, reads, globals⟩ := entry.preserved bound
  have before : HelperReads t.mem w.mem := mem.symm ▸ reads.nested enc.frame
  have granted := before.nested (checkerInside grant.frame)
  refine ⟨origin, ?_, ((globals.trans enc.globals).trans fixed).trans (.of_restored restore)⟩
  obtain ⟨prior, _, _, init, copied⟩ := copy.path
  intro p k gap buf
  rw [unchanged, frame _ _ (gap.storeField 0 (deleteFrame.toNat - 0x7000) (by decide)),
    post.frame _ _ (gap.storeField 336 832 (by decide)) (gap.storeField 1200 32 (by decide)),
    call.mem, takeMode_frame _ _ _ _ (gap.storeField 1184 8 (by decide)),
    copied.1 _ _ (buf.storeField 0 signature.length (by omega)), init,
    prepareSignature_frame _ _ _ _ (gap.storeField 1168 32 (by decide))]
  exact granted _ _ (gap.storeField 1056 576 (by decide)) buf

/-- The only writes outside the helper's two private regions are its stack
arguments and the single decision byte. -/
theorem HelperReturned.resultReads {ctx : LoopFrame} {result : Bool}
    (h : HelperReturned result t u v)
    (call : VectorAtSigCall hash signature key ptr address array s t ctx)
    (before : FullReads t.mem u.mem) :
    ∀ {a : Word} {k : Nat},
      DisjointRead 0x7000 1632 a k → DisjointRead (child sp) 16 a k →
      DisjointRead (child sp + 202) 1 a k → DisjointRead signatureBuffer 784 a k →
      readLE v.mem a k = readLE s.mem a k := by
  intro a k gap top byte buf
  rw [h.mem, decisionMemory, byte.read_store, before a k gap buf, call.mem]
  exact sigMemory_read _ top byte

/-- The actual decision byte and the rest of the interpreter state
are available after all nested calls, including signature verification. -/
theorem HelperReturned.resumeFull {result : Bool} (h : HelperReturned result t u v)
    (call : VectorAtSigCall hash signature key ptr address array s t)
    (keyed : 0 < key.length) (before : FullReads t.mem u.mem)
    (memory : CodeMemory hash signature key ptr address array t.regs u.mem) :
    AtResult hash signature key ptr address array result v := by
  apply h.resumeWith call keyed (h.resultReads call before) _ memory
  intro a fit low stack
  apply h.resultReads call before
  all_goals exact callerAway fit low stack (by decide)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
