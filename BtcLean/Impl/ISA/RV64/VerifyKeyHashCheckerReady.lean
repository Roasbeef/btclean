import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerEntry

/-!
  # The reached RV64 checker inputs

  Both encoding paths enter the same virtual method. Its prologue
  needs the argument registers, loaded text and operands. Preserve
  the consensus word as data in the saved interpreter frame.

  Checked claims:
  * The original checker invocation supplies the zero-word instance.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The real method entry has the original checker, both operand pointers
and the full mode word in its caller's saved register. -/
structure CheckerReady (hash signature key : List UInt8) (ptr address array : Word)
    (r : Nat → Word) (w : State) (bits : Word) : Prop where
  /-- The actual indirect transfer reaches the linked ECDSA method. -/
  pc : w.pc = coreRV64CheckECDSASignatureBase
  /-- The method receives the original checker, vectors and script code. -/
  args : CheckerArgsWith array w.regs bits
  /-- The method body is mapped at its entry address. -/
  mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature w.mem
  /-- The executable permissions cover every byte of this pinned method. -/
  access : TextAccess permissions coreRV64CheckECDSASignatureBase
    coreRV64CheckECDSASignature.size
  /-- The exact bytes in both vectors and the caller's script remain available. -/
  memory : CodeMemory hash signature key ptr address array r w.mem

/-- The original two encoding calls supply the checker inputs with
the zero consensus word. -/
theorem AtChecker.ready (h : AtChecker hash signature key ptr address array s t w) :
    CheckerReady hash signature key ptr address array t.regs w 0 :=
  ⟨h.pc, h.args, h.mapped, h.access, h.memory⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
