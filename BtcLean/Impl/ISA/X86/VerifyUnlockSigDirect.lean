import BtcLean.Impl.ISA.X86.VerifyUnlockSigExit

/-!
  # The empty suffix shift on the direct branch

  A signature of at most 27 bytes uses a single direct marker.
  The payload starts immediately after it. The requested move
  length is zero even when the future end is at byte 28.

  Checked claims:
  * The actual resolved import and responder preserve every byte.
  * The saved +150 link comes from the same measured call.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

/-- Direct insertion reaches the actual zero-count transfer with
its source just past the marker and its destination at the future end. -/
def DirectShift (signature : List UInt8) (stub back : State) : Prop :=
  BuilderShift (builderSP - 8) (coreAMD64BuildSignatureScriptBase + 150)
    (pushObject + 1) (pushObject + 1 + word signature.length) stub back

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original direct path reaches memmove, checks its resolved
target and receives the concrete response at the +150 return. -/
theorem PayloadCall.inlineShift
    (call : PayloadCall signature ptr x stub)
    (header : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (cap : AtCapacity signature ptr y x)
    (size : hash.length = 20) (short : signature.length ≤ 27) :
    ∃ back, DirectShift signature stub back := by
  have same := header.ready.path
  rw [HeaderPath, ite_eq_left (by omega)] at same
  have request := call.request
  dsimp only at request
  rw [ite_eq_left short, Spend.signatureHeader_length (by omega), ite_eq_left (by omega)] at request
  obtain ⟨pc, _, dst, src, len⟩ := request
  obtain ⟨_, align, read, saved⟩ := call.savedLink header cap
  rw [call.top] at align read saved
  rw [bodyLink, ite_eq_left short] at saved
  have path := cap.trace.trans call.trace
  rw [same] at path
  have room : UserSpan permissions.writable (pushObject + 1) 28 :=
    writable (by decide) (by decide)
  exact header.marker.shift size path pc call.top align read saved (by decide)
    src dst (readable (by decide)) (room.field signature.length 1 (by omega)) len

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
