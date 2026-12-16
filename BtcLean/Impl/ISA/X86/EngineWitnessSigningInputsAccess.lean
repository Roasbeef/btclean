import BtcLean.Impl.ISA.X86.EngineWitnessSigningInputsSave

/-!
  # The x86-64 input slot load

  Checked claims:
  * The granted table contains the current input at the computed address.
  * The transaction pointer supplies its original low version word.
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

/-- The scaled address used by the active table load agrees with
the original allocated slot, including after singleton selection. -/
theorem InputSite.slot (site : InputSite tx i hash sig method ptr q n s) :
    UserSpan site.held.ctx.space.outputs.grant.readable (s.regs 11 + 8 * s.regs 0) 8 ∧
      readLE s.mem (s.regs 11 + 8 * s.regs 0) 8 =
        TxCopy.row (TxCopy.position i n method.toUInt32) := by
  have row := site.held.ctx.indexed site.held.active
  have scale : 8 * word n = word (8 * n) := by
    rw [word, word, BitVec.ofNat_mul]
    rfl
  rw [site.slice.2.1, site.slice.2.2, scale]
  refine ⟨?_, row.slot⟩
  rw [row.address]
  exact (signingAccess site.held.ctx.space row.valid).1

/-- The measured encoder transaction header retains the four
original version bytes used for this input call. -/
theorem InputSite.version (site : InputSite tx i hash sig method ptr q n s) :
    (readLE s.mem (s.regs 2) 4).truncate 32 = tx.body.version.toBitVec := by
  rw [site.slice.1]
  exact (site.held.ctx.frame.serializerHeader site.held.ctx.data.header).version

/-- Index eight in the encoder's image group names WriteTxInBuf. -/
theorem SigningSerial.inputMethod (linked : SigningSerial m) :
    Loaded live old m btcdAMD64WriteTxInBufBase btcdAMD64WriteTxInBuf
      (UserSpan permissions.executable btcdAMD64WriteTxInBufBase btcdAMD64WriteTxInBuf.size) :=
  linked 8 rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
