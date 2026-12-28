import BtcLean.Impl.ISA.RV64.CoreScriptHashLoadedSpend
import BtcLean.Impl.ISA.RV64.CoreWitnessLoadedMemory
import BtcLean.Impl.ISA.RV64.CoreWitnessVerdict

/-!
  # The call of VerifyScript with a witness in the RV64 memory

  The call names the checker with prepared hashes and the vector of the
  witness items. All other arguments are those of the P2SH example.

  Checked claims:
  * The checker has the amount of the spent coin and the prepared hashes of
    the transaction.
  * The vector holds every item of the witness.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core.WitnessLoader (Prepared WitnessLimits cacheAt checkerAt prepared
  rowPlace rowsAt rowsOf rowsOf_length vectorAt)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (interval)
open BtcLean.Script (SigVersion CheckContext)
open CoreSpend (Data EcdsaClass Spending)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {lib : Library} {m : Memory} {flags : Script.Flags}
  {empty : Bool} {sig pk : List UInt8} {items : List (List UInt8)} {a table : Word} {n : Nat}
  {ctx : CheckContext}
  {coin : Coin} {version : SigVersion}

/-- The registers of the caller. A2 names the witness and A4 the checker. -/
def witnessRegisters (flags : Script.Flags) (i : Nat) : Word :=
  if i = 12 then vectorAt else if i = 14 then checkerAt else registers flags i

/-- The state at the entry of VerifyScript. -/
def witnessStart (flags : Script.Flags) (m : Memory) (sig pk : List UInt8)
    (items : List (List UInt8)) : State :=
  { start flags m sig pk items with regs := witnessRegisters flags }

/-- The arguments of the call. -/
def witnessCall (flags : Script.Flags) (sig pk : List UInt8) (items : List (List UInt8)) :
    VerifyCall :=
  { call flags sig pk items with
    g := witnessRegisters flags, witness := vectorAt, checker := checkerAt }

/-- The memory of the caller for one input. -/
abbrev witnessMemory (ctx : CheckContext) (coin : Coin) (items : List (List UInt8)) (empty : Bool)
    (sig pk : List UInt8) : Memory :=
  memory (witnessed ctx.tx.body ctx.index coin items) empty sig pk

/-- The transaction and the witness can be read. -/
theorem supplied (lo : 0x2400000 ≤ a.toNat) (fit : a.toNat + n ≤ 0x90000000) :
    Span permissions.readable a n :=
  interval (by omega) fun _ low high => .inr (.inl ⟨by omega, by omega⟩)

/-- The objects of the call. -/
theorem preparedCall (small : pk.length ≤ 10000) (limits : WitnessLimits items)
    (index : ctx.index < 2 ^ 32) :
    Prepared (witnessMemory ctx coin items empty sig pk) methods ctx.tx.body ctx.index coin
      items :=
  prepared (dataInstalled small limits) limits index

/-- The witness of the input in any memory that has the objects of the
call. -/
theorem suppliedInput {i : Nat} {body : TxBody} (held : Reserved H m)
    (h : Prepared m table body i coin items) (limits : WitnessLimits items) :
    CoreWitness.WitnessInput permissions H stack m vectorAt rowsAt (rowsOf items) := by
  have count := limits.count
  have size := rowsOf_length (items := items)
  have start : rowsAt.toNat = 0x30000000 := rfl
  have place := rowPlace limits
  exact {
    read := supplied (a := vectorAt) (by decide) (by decide)
    even := by decide
    own := held.owned (a := vectorAt) (by decide)
    away := apart (a := vectorAt) (.inr (by decide)) (by decide)
    first := h.first
    last := h.last
    items := {
      headers := h.rows
      even := by decide
      few := by omega
      read := supplied (by omega) (by omega)
      owned := held.owned (by omega)
      away := apart (.inr (by rw [start]; decide)) (by omega)
      rowRead := fun row mem => supplied (by have := place row mem; omega)
        (by have := place row mem; omega)
      rowOwned := fun row mem => held.owned (by have := place row mem; omega)
      rowAway := fun row mem => apart (.inr (by have := place row mem; omega))
        (by have := place row mem; omega) } }

/-- The witness of the input. -/
theorem witnessInput (held : Reserved H (witnessMemory ctx coin items empty sig pk))
    (small : pk.length ≤ 10000) (limits : WitnessLimits items) (index : ctx.index < 2 ^ 32) :
    CoreWitness.WitnessInput permissions H stack (witnessMemory ctx coin items empty sig pk)
      vectorAt rowsAt (rowsOf items) :=
  suppliedInput held (preparedCall small limits index) limits

/-- The checker and the transaction in any memory that has the objects of the
call. -/
theorem suppliedSpending (small : pk.length ≤ 10000) (limits : Spend.TxLimits ctx.tx.body)
    (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63) (paid : ctx.amount = coin.output.value)
    (h : Prepared (memory m empty sig pk) table ctx.tx.body ctx.index coin items)
    (keep : Tokenizer.Keeps Core.Legacy.region (Core.Legacy.image ctx.tx.body ctx.index coin)
      (memory m empty sig pk))
    (held : Reserved H (memory m empty sig pk))
    (place : 0x282d4 ≤ table.toNat ∧ table.toNat + 64 ≤ 0x1000000 ∧ table.toNat % 8 = 0)
    (kind : EcdsaClass permissions H lib stack (memory m empty sig pk) checkerAt table ctx.cache) :
    Spending permissions H lib stack (memory m empty sig pk) checkerAt table
      Core.Legacy.transaction cacheAt ctx version := by
  have entry : (table + 48#64).toNat = table.toNat + 48 := by
    rw [BitVec.toNat_add, show (48#64).toNat = 48 from rfl]
    omega
  exact {
    kind := kind
    object := {
      read := supplied (a := checkerAt) (by decide) (by decide)
      even := by decide
      own := held.owned (a := checkerAt) (by decide)
      away := apart (a := checkerAt) (.inr (by decide)) (by decide)
      method := h.method
      tx := h.tx
      index := h.index
      amount := by rwa [h.value]
      cache := h.cache
      entryRead := access (by omega) (by omega) (by omega)
      entryOwn := held.owned (by omega)
      entryAway := apart (.inr (by omega)) (by omega) }
    transaction := transaction limits keep held
    valid := valid
    amount := fun _ => h.value.trans (by rw [paid])
    cached := fun _ => {
      some := by decide
      area := foreign held (supplied (by decide) (by decide)) (by decide) (by decide)
      ready := h.ready
      prevouts := h.prevouts
      sequences := h.sequences
      outputs := h.outputs }
    constants := constants small held
    secp := library small held }

/-- The checker and the transaction. -/
theorem spending (small : pk.length ≤ 10000) (limits : Spend.TxLimits ctx.tx.body)
    (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63) (paid : ctx.amount = coin.output.value)
    (witness : WitnessLimits items)
    (held : Reserved H (witnessMemory ctx coin items empty sig pk))
    (plain : ctx.cache = none := by rfl) :
    Spending permissions H lib stack (witnessMemory ctx coin items empty sig pk) checkerAt methods
      Core.Legacy.transaction cacheAt ctx version :=
  suppliedSpending small limits valid amount paid
    (preparedCall small witness (by have := limits.inputs; omega)) (witnessedKeeps small witness)
    held (by decide) (.generic plain (field
      (j := imageIndex (coreRV64TransactionCheckerVTableBase + 64)) small rfl (by decide)))

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
