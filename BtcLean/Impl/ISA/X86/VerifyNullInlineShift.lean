import BtcLean.Impl.ISA.X86.VerifyNullBodyCall
import BtcLean.Impl.ISA.X86.VerifySavedPairInline

/-!
  # The exact zero-byte shift on inline script storage

  The caller retains a null signature and a separately allocated public key.

  Checked claims:
  * The linked import resumes the caller with the original bytes and direction flag.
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

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Eval.Signature
open Eval.InlineInsert
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

variable {stub back done last after : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original direct path reaches memmove, checks its resolved
target and receives the concrete response at the +150 return. -/
theorem inlineVectorShift
    (call : PayloadCall signature ptr x stub)
    (header : VectorSignatureHeader hash signature key array ptr address s t z out y)
    (cap : AtCapacity signature ptr y x)
    (size : hash.length = 20) (short : signature.length ≤ 27) :
    ∃ back, DirectShift signature stub back := by
  have same := header.ready.path
  rw [HeaderPath, ite_eq_left (by omega)] at same
  have request := call.request
  dsimp only at request
  rw [ite_eq_left short, Spend.signatureHeader_length (by omega), ite_eq_left (by omega)] at request
  obtain ⟨pc, _, dst, src, len⟩ := request
  obtain ⟨_, align, read, saved⟩ := vectorSavedLink call header cap
  rw [call.top] at align read saved
  rw [bodyLink, ite_eq_left short] at saved
  have path := cap.trace.trans call.trace
  rw [same] at path
  have room : UserSpan permissions.writable (pushObject + 1) 28 :=
    writable (by decide) (by decide)
  exact header.marker.shift size path pc call.top align read saved (by decide)
    src dst (readable (by decide)) (room.field signature.length 1 (by omega)) len

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
