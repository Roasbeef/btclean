import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSlots

/-!
  # The live input grant and x86-64 helper stack

  Checked claims:
  * The original grants allow the exact effective input read.
  * Each helper prologue fits below the live input cursor and flag.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The original input grant at the actual index supplies every
byte read from the current row under the final permissions. -/
theorem InputHeld.row (held : InputHeld tx i hash sig method ptr q n m) :
    let src := TxCopy.row (TxCopy.position i n method.toUInt32)
    UserSpan held.ctx.space.outputs.grant.readable src 96 ∧ CloneSpan src 96 := by
  have valid := (held.ctx.indexed held.active).valid
  have space := held.ctx.space
  have high := (CloneInput.fresh (valid.trans_le space.bounds.inputs)).1
  refine ⟨CloneArray.user ?_ high.2, high⟩
  exact (space.inputs.read.field _ _ (by omega)).mono space.outputs.prior.2.1

/-- The implicit one-byte read stays inside the actual granted row. -/
theorem InputHeld.firstByte (held : InputHeld tx i hash sig method ptr q n m) :
    UserSpan held.ctx.space.outputs.grant.readable
      (TxCopy.row (TxCopy.position i n method.toUInt32)) 1 := by
  simpa using held.row.1.field 0 1 (by decide)

/-- The helper's saved arguments and local stack leave the earlier
active cursor, no-witness flag and effective input and output data intact. -/
theorem InputHeld.stack {extent : Nat} (held : InputHeld tx i hash sig method ptr q n m)
    (frame : Framed m heap sp extent)
    (lo : 0x7000 ≤ sp.toNat) (hi : sp.toNat + extent ≤ (bodySP + 79).toNat) :
    InputHeld tx i hash sig method ptr q n heap :=
  held.after (WireFrame.stack frame lo (hi.trans (by decide))) hi

/-- The input stack is still writable under the successive allocation grants. -/
theorem wireWritable {addr : Word} {extent : Nat} (prior : permissions.Within p)
    (lo : 0x7000 ≤ addr.toNat) (hi : addr.toNat + extent ≤ 0x9000) :
    UserSpan p.writable addr extent :=
  (writable lo hi).mono (fun a h => ⟨h.1, prior.2.2 a h.2⟩)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
