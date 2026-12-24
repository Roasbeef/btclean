import BtcLean.Impl.ISA.Core.LegacyMessage
import BtcLean.Impl.ISA.SerializerWord
import BtcLean.Impl.ISA.X86.LegacyHashCode
import BtcLean.Impl.ISA.X86.LegacyHashInput

/-!
  # The fixed facts of an x86-64 legacy signature hash

  The record joins the caller's objects with the locals of the setup.

  Checked claims:
  * The facts survive every write of the input and output loops.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open WitnessHash

variable {p : Permissions} {sp fs script data tx dst : Word} {code : List UInt8} {body : TxBody}
  {i : Nat} {method : UInt8}

/-- The caller's objects and the fixed locals of one legacy signature
hash. -/
structure Signing (p : Permissions) (sp fs script data tx dst : Word) (code : List UInt8)
    (body : TxBody) (i : Nat) (method : UInt8) (m : Memory) : Prop
    extends Reading p sp fs script data code m where
  /-- The transaction with all of its records. -/
  object : Core.Legacy.Object (fun x => x.toNat < 2 ^ 47 ∧ p.readable x) zone sp m tx body
  /-- The fixed locals. -/
  locals : Locals m sp dst i (Core.Legacy.inputCount body method.toUInt32) method
  /-- The index names an input. -/
  valid : i < body.inputs.val.length

/-- These facts survive every write of the loops. -/
theorem Signing.after {m heap : Memory}
    (h : Signing p sp fs script data tx dst code body i method m)
    (keep : Changes (spots sp hot) m heap) :
    Signing p sp fs script data tx dst code body i method heap :=
  ⟨h.toReading.after keep (by decide), h.object.after keep (by decide), h.locals.after keep,
    h.valid⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
