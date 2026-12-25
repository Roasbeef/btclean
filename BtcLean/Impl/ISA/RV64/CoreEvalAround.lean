import BtcLean.Impl.ISA.RV64.CoreEvalFixed
import BtcLean.Impl.ISA.RV64.CoreEvalServices
import BtcLean.Impl.ISA.RV64.CoreEvalSpend

/-!
  # The fixed facts of a call of EvalScript on RV64

  The services, the frame, the script and the checker do not change while the
  loop runs. This module only names these facts. It has no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open CoreSpend
open BtcLean.Script (Context SpendContext)
open BtcLean.Secp256k1 (Point)

/-- The facts that hold during the whole call and do not mention its local
variables. The reference context `c` describes the same call. -/
structure EvalAround (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (cell : Word) (E : EvalCall) (table tx cache : Word) (ctx : SpendContext)
    (c : Context) (encode : Point → Vector UInt8 64) (pair : Nat → Nat → Vector UInt8 64) :
    Prop where
  /-- The library functions and the tables. -/
  services : Services p H lib S base encode pair
  /-- The frame, the arguments and the script. -/
  fixed : EvalFixed p H lib S base start cell E
  /-- The signature checker, the flags and the version. -/
  spend : EvalSpend p H S base E table tx cache ctx c.flags c.sigVersion
  /-- The script of the reference. -/
  code : E.code = c.script
  /-- The transaction checks of the reference. -/
  checker : c.checker = ctx.signatureChecker none none

end BtcLean.Impl.ISA.RV64.CoreEval
