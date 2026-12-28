import BtcLean.Impl.ISA.Core.Bip341.OfObject
import BtcLean.Impl.ISA.Core.TaprootLoader
import BtcLean.Impl.ISA.RV64.CoreHashLoaded
import BtcLean.Impl.ISA.RV64.CoreTaprootLoadedMemory
import BtcLean.Impl.ISA.RV64.CoreThrowLoaded
import BtcLean.Impl.ISA.RV64.CoreWitnessLoadedCall

/-!
  # The checker of a Taproot spend in the RV64 memory

  The caller's memory also has all spent outputs, the BIP341 hashes in the
  prepared object, the exception tables and, if the context has one, the
  signature cache.

  Checked claims:
  * The checker, the transaction, the prepared object and the code meet every
    condition of the Schnorr check, for every input of every transaction that
    fits.
  * The same checker meets the conditions of the ECDSA check.
  * Both hold for the generic checker and for the one with a signature cache.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core (LoadedCache SchnorrPlaces)
open BtcLean.Impl.ISA.Core.CacheLoader (Ready cacheInstalled cacheMemory cachePlace ready)
open BtcLean.Impl.ISA.Core.Legacy (Installed dataAt)
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits scripts scriptsAt spentAt
  spentInstalled spentMemory spentParts spentPlace txKept)
open BtcLean.Impl.ISA.Core.WitnessLoader (Prepared WitnessLimits cacheAt checkerAt dataPlace
  prepared)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (CheckContext SigVersion)
open CoreSpend (Data Spending)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {lib : Library} {m : Memory} {empty : Bool}
  {sig pk : List UInt8} {items : List (List UInt8)} {ctx : CheckContext} {coin : Coin}
  {input : TxIn} {out : TxOut} {seen : Option LoadedCache}

/-- The objects of the spend. The signature, the key and the places for the
result belong to one check. -/
def tapPlaces (seen : Option LoadedCache) (ctx : CheckContext) : SchnorrPlaces where
  this := checkerAt
  table := methodsOf seen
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
hashes, the signature cache `seen` if there is one, the block functions of the
hashes, the code of the caching checker and the exception tables. -/
def revealed (seen : Option LoadedCache) (ctx : CheckContext) (coin : Coin) (items : List (List
  UInt8)) : Memory :=
  thrown (cached (hashed (cacheMemory (spentMemory (witnessedBy (methodsOf seen) ctx.tx.body
    ctx.index coin items) ctx.tx.body ctx.spentOutputs) seen)))

/-- The code and the exception tables lie below the data of the spend. -/
private theorem thrownData {ls : List Segment} (small : pk.length ≤ 10000) (data : Installed m ls)
    (place : ∀ s ∈ ls, 0x3600000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x90000000) :
    Installed (memory (thrown (cached (hashed m))) empty sig pk) ls :=
  suppliedData small (fun s mem j lt => by
    have := place s mem
    have high : 0x1000000 ≤ (s.start + word j).toNat := by
      rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact (thrown_kept (.inr high)).trans ((cached_kept (.inr high)).trans
      ((hashed_kept (.inr high)).trans (data s mem j lt)))) place

/-- The checker and the witness are there. -/
theorem revealedPrepared (small : pk.length ≤ 10000) (outputs : SpentLimits ctx.spentOutputs)
    (witness : WitnessLimits items) (index : ctx.index < 2 ^ 32) :
    Prepared (memory (revealed seen ctx coin items) empty sig pk) (methodsOf seen) ctx.tx.body
      ctx.index coin items :=
  prepared (thrownData small (Core.CacheLoader.dataInstalled
    (Core.TaprootLoader.dataInstalled (witnessedData witness) outputs witness) witness)
    fun s mem => by
      have := dataPlace witness s mem
      omega) witness index

/-- So is the transaction. -/
theorem revealedKeeps (small : pk.length ≤ 10000) (outputs : SpentLimits ctx.spentOutputs)
    (witness : WitnessLimits items) :
    Tokenizer.Keeps Core.Legacy.region (Core.Legacy.image ctx.tx.body ctx.index coin)
      (memory (revealed seen ctx coin items) empty sig pk) :=
  suppliedKeeps small fun a inside =>
    (thrown_kept (by unfold Core.Legacy.region at inside; omega)).trans
      ((cached_kept (by unfold Core.Legacy.region at inside; omega)).trans
        ((hashed_kept (by unfold Core.Legacy.region at inside; omega)).trans
          (Core.CacheLoader.txKept (txKept (witnessedTx witness) outputs) a inside)))

/-- So are the spent outputs and the BIP341 hashes. -/
theorem revealedSpent (small : pk.length ≤ 10000) (outputs : SpentLimits ctx.spentOutputs) :
    Installed (memory (revealed seen ctx coin items) empty sig pk)
      (spentParts ctx.tx.body ctx.spentOutputs) :=
  thrownData small (Core.CacheLoader.spentInstalled (spentInstalled outputs) outputs)
    fun s mem => by
    have := spentPlace outputs s mem
    omega

/-- So is the signature cache. -/
theorem revealedCache (small : pk.length ≤ 10000) {one : LoadedCache} (some : seen = some one) :
    Ready (memory (revealed seen ctx coin items) empty sig pk) one :=
  ready (thrownData small (by rw [some]; exact cacheInstalled) fun s mem => by
    have := cachePlace s mem
    omega)

/-- The checker as the ECDSA rules and the interpreter read it. -/
theorem revealedMain (small : pk.length ≤ 10000) (limits : Spend.TxLimits ctx.tx.body)
    (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63) (paid : ctx.amount = coin.output.value)
    (outputs : SpentLimits ctx.spentOutputs) (witness : WitnessLimits items)
    (sha : lib.Covers (CoreSha.library permissions)) (answers : Answers H lib seen ctx.cache)
    (held : Reserved H (memory (revealed seen ctx coin items) empty sig pk)) (version : SigVersion)
      :
    Spending permissions H lib stack (memory (revealed seen ctx coin items) empty sig pk) checkerAt
      (methodsOf seen) Core.Legacy.transaction cacheAt ctx version :=
  suppliedSpending small limits valid amount paid
    (revealedPrepared small outputs witness (by have := limits.inputs; omega))
    (revealedKeeps small outputs witness) held methodsPlace
    (ecdsaClass small held sha answers fun _ => revealedCache small)

/-- The checker and all objects behind it. -/
theorem tapSpending (small : pk.length ≤ 10000) (limits : Spend.TxLimits ctx.tx.body)
    (outputs : SpentLimits ctx.spentOutputs) (witness : WitnessLimits items)
    (count : ctx.spentOutputs.length = ctx.tx.body.inputs.val.length)
    (selected : ctx.tx.body.inputs.val[ctx.index]? = some input)
    (spent : ctx.spentOutputs[ctx.index]? = some out)
    (sha : lib.Covers (CoreSha.library permissions)) (answers : Answers H lib seen ctx.cache)
    (held : Reserved H (memory (revealed seen ctx coin items) empty sig pk)) :
    CoreTaproot.Spending permissions H lib stack (memory (revealed seen ctx coin items) empty sig
      pk)
      (tapPlaces seen ctx) ctx input out := by
  have index : ctx.index < 2 ^ 32 := by
    have := limits.inputs
    obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp selected
    omega
  have h := revealedPrepared (seen := seen) (coin := coin) (empty := empty) (sig := sig) small
    outputs witness
    index
  have keep := revealedKeeps (seen := seen) (coin := coin) (empty := empty) (sig := sig) small
    outputs witness
  have layout := Core.Legacy.bodyAt (Core.Legacy.kept limits keep) limits
  have tx := transaction limits keep held
  obtain ⟨low, high, even⟩ := methodsPlace (seen := seen)
  have first : (methodsOf seen + 8#64).toNat = (methodsOf seen).toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl]
    omega
  have verify : (methodsOf seen + 56#64).toNat = (methodsOf seen).toNat + 56 := by
    rw [BitVec.toNat_add, show (56#64).toNat = 56 from rfl]
    omega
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
    entry := foreign (a := methodsOf seen + 8#64) held (readable (by omega) (by omega)) (by omega)
      (by omega)
    entryEven := (by omega : (methodsOf seen + 8#64).toNat % 8 = 0)
    method := (methodsAt small).2
    verifyEntry := foreign (a := methodsOf seen + 56#64) held (readable (by omega) (by omega))
      (by omega)
      (by omega)
    verifyEven := (by omega : (methodsOf seen + 56#64).toNat % 8 = 0)
    kind := schnorrClass small held sha answers fun _ => revealedCache small
    transaction := by
      have operands := tx.object.taproot tx.even tx.inputsEven tx.outputsEven selected
      rw [layout.inputStart] at operands
      exact operands
    prepared := Core.TaprootLoader.prepared (revealedSpent small outputs) outputs
      (fun a n lo hi => foreign held (supplied (by omega) (by omega)) (by omega)
        (by omega)) count spent
    texts := schnorrCode small
    secp := xonlyCode small
    table := foreign held (readable (by decide)) (by decide) (by decide)
    slot := foreign held (readable (by decide)) (by decide) (by decide)
    context := foreign held (readable (by decide +kernel)) (by decide) (by decide +kernel)
    tagArea := foreign held (readable (by decide)) (by decide) (by decide)
    tag := tagged (j := imageIndex coreRV64HasherTapSighash) small rfl (by decide)
    constants := constants small held }

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
