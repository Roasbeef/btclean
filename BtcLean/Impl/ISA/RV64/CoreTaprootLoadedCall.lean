import BtcLean.Impl.ISA.Core.Bip341.OfObject
import BtcLean.Impl.ISA.Core.TaprootLoader
import BtcLean.Impl.ISA.RV64.CoreHashLoaded
import BtcLean.Impl.ISA.RV64.CoreTaprootLoadedMemory
import BtcLean.Impl.ISA.RV64.CoreThrowLoaded
import BtcLean.Impl.ISA.RV64.CoreWitnessLoadedCall

/-!
  # The checker of a Taproot spend in the RV64 memory

  The caller's memory also has all spent outputs, the BIP341 hashes in the
  prepared object and the exception tables.

  Checked claims:
  * The checker, the transaction, the prepared object and the code meet every
    condition of the Schnorr check, for every input of every transaction that
    fits.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core (SchnorrPlaces)
open BtcLean.Impl.ISA.Core.Legacy (Installed dataAt)
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits scripts scriptsAt spentAt
  spentInstalled spentMemory spentParts spentPlace txKept)
open BtcLean.Impl.ISA.Core.WitnessLoader (Prepared WitnessLimits cacheAt checkerAt dataPlace
  prepared)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open CoreSpend (Data)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {m : Memory} {empty : Bool} {sig pk : List UInt8}
  {items : List (List UInt8)} {ctx : SpendContext} {coin : Coin} {input : TxIn} {out : TxOut}

/-- The objects of the spend. The signature, the key and the places for the
result belong to one check. -/
def tapPlaces (ctx : SpendContext) : SchnorrPlaces where
  this := checkerAt
  table := methods
  sig := 0
  len := 0
  key := 0
  exec := 0
  err := 0
  tx := Core.Legacy.transaction
  row := Core.Legacy.entry 0x2500000 104 ctx.index
  data := cacheAt
  coin := Core.Legacy.entry spentAt 40 ctx.index
  script := dataAt scriptsAt (scripts ctx.spentOutputs) ctx.index

/-- The caller's memory with the witness, the spent outputs, all prepared
hashes, the block functions of the hashes and the exception tables. -/
def revealed (ctx : SpendContext) (coin : Coin) (items : List (List UInt8)) : Memory :=
  thrown (hashed
    (spentMemory (witnessed ctx.tx.body ctx.index coin items) ctx.tx.body ctx.spentOutputs))

/-- The block functions and the exception tables lie below the data of the
spend. -/
private theorem thrownData {ls : List Segment} (small : pk.length ≤ 10000) (data : Installed m ls)
    (place : ∀ s ∈ ls, 0x3500000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x4000000) :
    Installed (memory (thrown (hashed m)) empty sig pk) ls :=
  suppliedData small (fun s mem j lt => by
    have := place s mem
    refine (thrown_kept (.inr ?_)).trans ((hashed_kept (.inr ?_)).trans (data s mem j lt)) <;>
    · rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega) place

/-- The checker and the witness are there. -/
theorem revealedPrepared (small : pk.length ≤ 10000) (outputs : SpentLimits ctx.spentOutputs)
    (witness : WitnessLimits items) (index : ctx.index < 2 ^ 32) :
    Prepared (memory (revealed ctx coin items) empty sig pk) methods ctx.tx.body ctx.index coin
      items :=
  prepared (thrownData small
    (Core.TaprootLoader.dataInstalled (witnessedData witness) outputs witness) fun s mem => by
      have := dataPlace witness s mem
      omega) witness index

/-- So is the transaction. -/
theorem revealedKeeps (small : pk.length ≤ 10000) (outputs : SpentLimits ctx.spentOutputs)
    (witness : WitnessLimits items) :
    Tokenizer.Keeps Core.Legacy.region (Core.Legacy.image ctx.tx.body ctx.index coin)
      (memory (revealed ctx coin items) empty sig pk) :=
  suppliedKeeps small fun a inside =>
    (thrown_kept (by unfold Core.Legacy.region at inside; omega)).trans
      ((hashed_kept (by unfold Core.Legacy.region at inside; omega)).trans
        (txKept (witnessedTx witness) outputs a inside))

/-- So are the spent outputs and the BIP341 hashes. -/
theorem revealedSpent (small : pk.length ≤ 10000) (outputs : SpentLimits ctx.spentOutputs) :
    Installed (memory (revealed ctx coin items) empty sig pk)
      (spentParts ctx.tx.body ctx.spentOutputs) :=
  thrownData small (spentInstalled outputs) fun s mem => by
    have := spentPlace outputs s mem
    omega

/-- The checker and all objects behind it. -/
theorem tapSpending (small : pk.length ≤ 10000) (limits : Spend.TxLimits ctx.tx.body)
    (outputs : SpentLimits ctx.spentOutputs) (witness : WitnessLimits items)
    (count : ctx.spentOutputs.length = ctx.tx.body.inputs.val.length)
    (selected : ctx.tx.body.inputs.val[ctx.index]? = some input)
    (spent : ctx.spentOutputs[ctx.index]? = some out)
    (held : Reserved H (memory (revealed ctx coin items) empty sig pk)) :
    CoreTaproot.Spending permissions H stack (memory (revealed ctx coin items) empty sig pk)
      (tapPlaces ctx) ctx input out := by
  have index : ctx.index < 2 ^ 32 := by
    have := limits.inputs
    obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp selected
    omega
  have h := revealedPrepared (coin := coin) (empty := empty) (sig := sig) small outputs witness
    index
  have keep := revealedKeeps (coin := coin) (empty := empty) (sig := sig) small outputs witness
  have layout := Core.Legacy.bodyAt (Core.Legacy.kept limits keep) limits
  have tx := transaction limits keep held
  exact {
    checker := foreign (a := checkerAt) held (supplied (by decide) (by decide)) (by decide)
      (by decide)
    checkerEven := (by decide : checkerAt.toNat % 8 = 0)
    first := h.method
    body := h.tx
    index := by
      erw [h.index]
      exact BitVec.setWidth_ofNat_of_le (by decide) _
    data := h.cache
    present := (by decide : cacheAt ≠ 0)
    entry := foreign (a := methods + 8#64) held (readable (by decide)) (by decide) (by decide)
    entryEven := (by decide : (methods + 8#64).toNat % 8 = 0)
    method := field (a := methods + 8#64)
      (j := imageIndex (coreRV64TransactionCheckerVTableBase + 24)) small rfl (by decide)
    verifyEntry := foreign (a := methods + 56#64) held (readable (by decide)) (by decide)
      (by decide)
    verifyEven := (by decide : (methods + 56#64).toNat % 8 = 0)
    verify := field (a := methods + 56#64)
      (j := imageIndex (coreRV64TransactionCheckerVTableBase + 72)) small rfl (by decide)
    transaction := by
      have operands := tx.object.taproot tx.even tx.inputsEven tx.outputsEven selected
      rw [layout.inputStart] at operands
      exact operands
    prepared := Core.TaprootLoader.prepared (revealedSpent small outputs) outputs
      (fun a n lo hi => foreign held (supplied (by omega) hi) (by omega) hi) count spent
    texts := schnorrCode small
    secp := xonlyCode small
    table := foreign held (readable (by decide)) (by decide) (by decide)
    slot := foreign held (readable (by decide)) (by decide) (by decide)
    context := foreign held (readable (by decide +kernel)) (by decide) (by decide +kernel)
    tagArea := foreign held (readable (by decide)) (by decide) (by decide)
    tag := tagged (j := imageIndex coreRV64HasherTapSighash) small rfl (by decide)
    constants := constants small held }

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
