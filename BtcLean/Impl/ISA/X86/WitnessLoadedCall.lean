import BtcLean.Impl.ISA.X86.ScriptHashLoadedSpend
import BtcLean.Impl.ISA.X86.WitnessLoadedMemory
import BtcLean.Impl.ISA.X86.WitnessVerdict

/-!
  # The call of VerifyScript with a witness in the concrete memory

  The call names the second checker and the vector of the witness items. All
  other arguments are those of the P2SH example.

  Checked claims:
  * The checker has the amount of the spent coin and the prepared hashes of
    the transaction.
  * The vector holds every item of the witness.
  * The registers and the memory are those of a call to VerifyScript.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core.WitnessLoader (Prepared WitnessLimits cacheAt checkerAt prepared
  rowPlace rowsAt rowsOf rowsOf_length vectorAt)
open BtcLean.Impl.ISA.Tokenizer (Keeps word)
open BtcLean.Script (SigVersion CheckContext)
open Verify.SequencePool (permissions imageIndex readable)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {lib : Library} {m : Memory} {flags : Script.Flags}
  {f : Flags} {empty : Bool} {sig pk : List UInt8} {items : List (List UInt8)} {k : Nat}
  {ctx : CheckContext} {coin : Coin} {version : SigVersion}

/-- The registers of the caller. RDX names the witness and R8 the checker. -/
def witnessRegisters (flags : Script.Flags) (i : Nat) : Word :=
  if i = 2 then vectorAt else if i = 8 then checkerAt else registers flags i

/-- The state at the entry of VerifyScript. -/
def witnessStart (flags : Script.Flags) (f : Flags) (m : Memory) (sig pk : List UInt8)
    (items : List (List UInt8)) : State :=
  { start flags f m sig pk items with regs := witnessRegisters flags }

/-- The arguments of the call. -/
def witnessCall (flags : Script.Flags) (sig pk : List UInt8) (items : List (List UInt8)) :
    VerifyCall :=
  { call flags sig pk items with
    g := witnessRegisters flags, witness := vectorAt, checker := checkerAt }

/-- The memory of the caller for one input. -/
abbrev witnessMemory (ctx : CheckContext) (coin : Coin) (items : List (List UInt8)) (empty : Bool)
    (sig pk : List UInt8) : Memory :=
  memory (carried (witnessed ctx.tx.body ctx.index coin items)) empty sig pk

/-- The objects of the call. -/
theorem preparedCall (small : pk.length ≤ 10000) (limits : WitnessLimits items)
    (index : ctx.index < 2 ^ 32) :
    Prepared (witnessMemory ctx coin items empty sig pk) coreAMD64TransactionCheckerSlot
      ctx.tx.body ctx.index coin items :=
  prepared (dataInstalled small limits) limits index

/-- The witness of the input. -/
theorem witnessInput (held : Reserved H (witnessMemory ctx coin items empty sig pk))
    (small : pk.length ≤ 10000) (limits : WitnessLimits items)
    (index : ctx.index < 2 ^ 32) :
    Witness.WitnessInput permissions H stack (witnessMemory ctx coin items empty sig pk) vectorAt
      rowsAt (rowsOf items) := by
  have h := preparedCall (coin := coin) (empty := empty) (sig := sig) small limits index
  have count := limits.count
  have size := rowsOf_length (items := items)
  have start : rowsAt.toNat = 0x30000000 := rfl
  have place := rowPlace limits
  exact {
    read := readable (a := vectorAt) (by decide)
    own := held.owned (a := vectorAt) (by decide)
    away := apart (a := vectorAt) (.inr (by decide)) (by decide)
    first := h.first
    last := h.last
    items := {
      headers := h.rows
      few := by omega
      read := readable (by omega)
      owned := held.owned (by omega)
      away := apart (.inr (by rw [start]; decide)) (by omega)
      rowRead := fun row mem => readable (by have := place row mem; omega)
      rowOwned := fun row mem => held.owned (by have := place row mem; omega)
      rowAway := fun row mem => apart (.inr (by have := place row mem; omega))
        (by have := place row mem; omega) } }

/-- The checker and the transaction. -/
theorem spending (small : pk.length ≤ 10000)
    (limits : Spend.TxLimits ctx.tx.body) (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63) (paid : ctx.amount = coin.output.value)
    (witness : WitnessLimits items)
    (held : Reserved H (witnessMemory ctx coin items empty sig pk))
    (plain : ctx.cache = none := by rfl) :
    CheckSig.Spending permissions H lib stack (witnessMemory ctx coin items empty sig pk) checkerAt
      coreAMD64TransactionCheckerSlot Core.Legacy.transaction cacheAt ctx version := by
  have entry := (Verify.SequencePool.KeyHash.flagMemory.entry (sig := [])
    (carried (witnessed ctx.tx.body ctx.index coin items)) empty .none (by decide) small).keep
  have keep : Keeps Core.Legacy.region (Core.Legacy.image ctx.tx.body ctx.index coin)
      (witnessMemory ctx coin items empty sig pk) := Core.LongUnlock.keeps fun a inside =>
    (entry a inside).trans (witnessedKeeps witness a inside)
  have index : ctx.index < 2 ^ 32 := by
    have := limits.inputs
    omega
  have h := preparedCall (coin := coin) (empty := empty) (sig := sig) small witness index
  exact {
    kind := .generic plain (field
      (j := imageIndex (coreAMD64TransactionCheckerSlot + 48)) small rfl (by decide))
    object := {
      read := readable (a := checkerAt) (by decide)
      own := held.owned (a := checkerAt) (by decide)
      away := apart (a := checkerAt) (.inr (by decide)) (by decide)
      method := h.method
      tx := h.tx
      index := h.index
      amount := by rwa [h.value]
      cache := h.cache
      entryRead := readable (by decide)
      entryOwn := held.owned (by decide)
      entryAway := apart (.inr (by decide)) (by decide) }
    transaction := Core.Legacy.Object.loaded (Core.Legacy.kept limits keep) limits
      fun a n lo hi => foreign held (by omega) (by omega)
    valid := valid
    amount := fun _ => h.value.trans (by rw [paid])
    cached := fun _ => {
      some := by decide
      area := foreign held (by decide) (by decide)
      ready := h.ready
      prevouts := h.prevouts
      sequences := h.sequences
      outputs := h.outputs }
    one := image (j := imageIndex coreAMD64LegacyOneBase) small rfl (by decide +kernel)
    oneRange := foreign held (by decide) (by decide)
    secp := {
      mapped := curve small
      slotOwn := held.owned (by decide)
      slotAway := apart (.inr (by decide)) (by decide)
      own := held.owned (by decide +kernel)
      away := apart (.inr (by decide +kernel)) (by decide +kernel) } }

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
