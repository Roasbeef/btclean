import BtcLean.Impl.ISA.X86.CheckSigCheckerObject
import BtcLean.Impl.ISA.X86.CheckSigHashFrame
import BtcLean.Impl.ISA.X86.CheckSigSecpHeld
import BtcLean.Impl.ISA.X86.CheckSigVerifierClass
import BtcLean.Script.Spend.CheckContext

/-!
  # The caller's spend as x86-64 EvalChecksig finds it

  The interpreter passes a checker object. It refers to the transaction,
  the input index, the amount and the prepared transaction hashes. The
  objects belong to the caller and lie outside the helper's stack.

  Checked claims:
  * The amount and the prepared hashes are needed for BIP143 only.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SigVersion CheckContext)

/-- The objects of one spend outside the helper's stack `S`. -/
structure Spending (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (checker table tx cache : Word) (ctx : CheckContext) (version : SigVersion) :
    Prop where
  /-- The checker with its method table. -/
  object : CheckerObject p H S base checker table tx (word ctx.index) cache
  /-- Its class. It has a signature cache exactly when `ctx` has one. -/
  kind : EcdsaClass p H lib S base checker table ctx.cache
  /-- The transaction with all of its records. -/
  transaction : HeldTx p H S base tx ctx.tx.body
  /-- The index names an input. -/
  valid : ctx.index < ctx.tx.body.inputs.val.length
  /-- The amount of the spent output. -/
  amount : version = .witnessV0 → readLE base (checker + 24#64) 8 = ctx.amount.toBitVec
  /-- The prepared transaction hashes. -/
  cached : version = .witnessV0 →
    Core.Bip143.Cached (Held p H base) (0#64, S.2) S.1 base cache ctx.tx.body
  /-- The constant legacy digest is mapped. -/
  one : Mapped coreAMD64LegacyOneBase coreAMD64LegacyOne base
  /-- It is a caller range. -/
  oneRange : StackBlock.Foreign (Held p H base) (0#64, S.2) S.1 coreAMD64LegacyOneBase 32
  /-- The secp256k1 functions and their context. -/
  secp : SecpHeld p H S base

end BtcLean.Impl.ISA.X86.CheckSig
