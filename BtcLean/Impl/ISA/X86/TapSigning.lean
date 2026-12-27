import BtcLean.Impl.ISA.X86.CoreTaprootSpending
import BtcLean.Impl.ISA.X86.InterpreterCallData
import BtcLean.Impl.ISA.X86.XOnlyLibrary

/-!
  # The objects behind the signature checks of a tapscript on x86-64

  A tapscript checks Schnorr signatures with the checker of the input and
  with the execution data of the caller. The checker and the objects behind
  it are those of the key path. The execution data holds the hash of the
  leaf and the annex from the start of the call. Its budget, separator and
  output cache belong to the contract of the loop.

  Checked claims:
  * The facts name the memory at the start of EvalScript only.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core (SchnorrPlaces)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CoreTaproot (Spending)
open BtcLean.Script (Context CheckContext)
open BtcLean.Secp256k1 (Point)
open BtcLean.Script.Sighash.Taproot (shaAnnex shaSingleOutput)
open BtcLean.Serialize
open ShaReply (argument)

/-- The checker of the call `E` and the execution data in the memory `start`
at the entry of EvalScript, for the input that `ctx` verifies with the annex
`annex` and the leaf `leaf`. The reference context `c` has the same checker.
The places `P` name the checker and the objects behind it. The library `lib`
has the curve functions of the Schnorr check. -/
structure TapSigning (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (E : EvalCall) (P : SchnorrPlaces) (ctx : CheckContext) (input : TxIn)
    (out : TxOut) (annex : Option (List UInt8)) (leaf : Hash256) (c : Context)
    (encode : Point → Vector UInt8 64) : Prop where
  /-- The curve functions of the Schnorr check. -/
  curve : lib.Covers (XOnly.library p encode)
  /-- The reference checks with the same annex and leaf. -/
  checker : c.checker = ctx.spendChecker.signatureChecker annex (some leaf)
  /-- The checker of the call. -/
  this : P.this = E.checker
  /-- The checker and the objects behind it. -/
  spend : Spending p H lib S base P ctx input out
  /-- The execution data is aligned. -/
  even : E.exec.toNat % 8 = 0
  /-- The leaf hash is set. -/
  hashed : readLE start E.exec 1 = 1
  /-- The leaf hash. -/
  hash : argument start (E.exec + 1#64) 32#64 = leaf.bytes
  /-- The annex fields are set. -/
  checked : readLE start (E.exec + 40#64) 1 = 1
  /-- The next byte tells whether there is an annex. -/
  present : readLE start (E.exec + 41#64) 1 = if annex.isSome then 1 else 0
  /-- The hash of the annex. -/
  annexed : ∀ a, annex = some a → argument start (E.exec + 42#64) 32#64 = shaAnnex a
  /-- The budget is set. -/
  init : readLE start (E.exec + 74#64) 1 ≠ 0
  /-- The hash of the output that SINGLE signs, if there is one. -/
  single : E.single = if ctx.index < ctx.tx.body.outputs.val.length then
    some (shaSingleOutput ctx.tx.body.outputs.val ctx.index) else none

end BtcLean.Impl.ISA.X86.Interpreter
