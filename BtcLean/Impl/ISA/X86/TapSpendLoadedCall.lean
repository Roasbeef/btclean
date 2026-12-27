import BtcLean.Impl.ISA.Core.Bip341.OfObject
import BtcLean.Impl.ISA.X86.CoreTaprootCommitting
import BtcLean.Impl.ISA.X86.CoreTapscriptLinked
import BtcLean.Impl.ISA.X86.TapSpendLoadedMemory
import BtcLean.Impl.ISA.X86.WitnessLoadedCall

/-!
  # The checker of a Taproot spend in the concrete memory on x86-64

  The caller's memory has all spent outputs, the BIP341 hashes in the
  prepared object, the code of the Taproot rules and the hash contexts of the
  Taproot tags.

  Checked claims:
  * `tapSpending`: the checker, the transaction, the prepared object and the
    code meet every condition of the Schnorr check, for every input of every
    transaction that fits.
  * `committing`, `tapLinked`: the code and the hash contexts of the
    commitment check and the test for OP_SUCCESS are there.
  * `tapInput`, `tapWitnessSpending`: the witness and the checker as the
    witness rules read them.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core (SchnorrPlaces)
open BtcLean.Impl.ISA.Core.Legacy (dataAt)
open BtcLean.Impl.ISA.Core.TaprootLoader (SpentLimits scripts scriptsAt spentAt tagSegment
  tagSegment_buffered)
open BtcLean.Impl.ISA.Core.WitnessLoader (Prepared WitnessLimits cacheAt checkerAt prepared
  rowPlace rowsAt rowsOf rowsOf_length vectorAt)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (Keeps word)
open BtcLean.Script (SigVersion CheckContext)
open Verify.SequencePool (permissions executable imageIndex readable)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {lib : Library} {empty : Bool}
  {sig pk : List UInt8} {items : List (List UInt8)} {ctx : CheckContext} {coin : Coin}
  {input : TxIn} {out : TxOut}
  {version : SigVersion}

/-- The memory of the caller for a Taproot spend. -/
abbrev tapMemory (ctx : CheckContext) (coin : Coin) (items : List (List UInt8)) (empty : Bool)
    (sig pk : List UInt8) : Memory :=
  memory (carried (revealed ctx coin items)) empty sig pk

/-- The objects of the spend. The signature, the key and the places for the
result belong to one check. -/
def tapPlaces (ctx : CheckContext) : SchnorrPlaces where
  this := checkerAt
  table := coreAMD64TransactionCheckerSlot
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

/-- A listed Taproot function is mapped and can be executed. -/
private theorem tapCode {a : Word} {code : Array (BitVec 8)} (small : pk.length ≤ 10000)
    (listed : Segment.image a code ∈ tapParts)
    (ok : 0x50000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0xc00000) :
    Mapped a code (tapMemory ctx coin items empty sig pk) ∧
      UserSpan permissions.executable a code.size :=
  ⟨tapImage small listed, executable ok.1 ok.2⟩

/-- A listed tag context has absorbed the prefix of its tag. -/
private theorem tagged {a : Word} {tag : String} (small : pk.length ≤ 10000)
    (listed : tagSegment a tag ∈ tapParts) :
    Core.Sha.Buffered (tapMemory ctx coin items empty sig pk) a (Core.Bip341.tagPrefix tag) :=
  tagSegment_buffered fun j lt => tapInstalled small _ listed j lt

/-- The services that hash and copy. -/
private theorem hashServices (small : pk.length ≤ 10000) (k : CoreSha.Service) :
    Mapped k.base k.code (tapMemory ctx coin items empty sig pk) ∧
      UserSpan permissions.executable k.base k.code.size := by
  have listed : (Verify.SequencePool.parts pk)[imageIndex k.base]? =
      some (.image k.base k.code) := by
    cases k <;> rfl
  refine ⟨image small listed ?_, ?_⟩
  · cases k <;> decide +kernel
  · cases k <;> exact executable (by decide +kernel) (by decide +kernel)

/-- The functions of the Schnorr check. -/
theorem schnorrCode (small : pk.length ≤ 10000) :
    CheckSchnorr.Texts permissions (tapMemory ctx coin items empty sig pk) where
  check := tapCode small (List.mem_of_getElem? (i := 8) rfl) (by decide +kernel)
  ctor := tapCode small (List.mem_of_getElem? (i := 0) rfl) (by decide +kernel)
  hash := tapCode small (List.mem_of_getElem? (i := 7) rfl) (by decide +kernel)
  verify := tapCode small (List.mem_of_getElem? (i := 1) rfl) (by decide +kernel)
  services := hashServices small

/-- The functions of libsecp256k1 for x-only keys and their context. -/
theorem xonlyCode (small : pk.length ≤ 10000) :
    XOnly.Linked permissions (tapMemory ctx coin items empty sig pk) where
  code k := by
    cases k
    · exact tapCode small (List.mem_of_getElem? (i := 10) rfl) (by decide +kernel)
    · exact tapCode small (List.mem_of_getElem? (i := 12) rfl) (by decide +kernel)
    · exact tapCode small (List.mem_of_getElem? (i := 11) rfl) (by decide +kernel)
    · exact ⟨image (j := imageIndex coreAMD64MemmovePLTBase) small rfl (by decide +kernel),
        executable (by decide +kernel) (by decide +kernel)⟩
  slot := field (j := imageIndex coreAMD64SecpContextSlotBase) small rfl (by decide)
  slotRead := readable (by decide)
  context := image (j := imageIndex coreAMD64SecpContextBase) small rfl (by decide +kernel)
  contextRead := readable (by decide +kernel)

/-- The code and the hash contexts of the commitment check. -/
theorem committing (small : pk.length ≤ 10000)
    (held : Reserved H (tapMemory ctx coin items empty sig pk)) :
    CoreTaproot.Committing permissions H stack (tapMemory ctx coin items empty sig pk) where
  texts := {
    routines := by
      simp only [CoreTaproot.commitCodes, CoreTapRoot.codes, CoreTapCheck.codes,
        List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
        false_imp_iff, implies_true, and_true]
      exact ⟨tapCode small (List.mem_of_getElem? (i := 6) rfl) (by decide +kernel),
        tapCode small (List.mem_of_getElem? (i := 5) rfl) (by decide +kernel),
        tapCode small (List.mem_of_getElem? (i := 4) rfl) (by decide +kernel),
        tapCode small (List.mem_of_getElem? (i := 3) rfl) (by decide +kernel),
        tapCode small (List.mem_of_getElem? (i := 2) rfl) (by decide +kernel)⟩
    services := hashServices small }
  leafArea := foreign held (by decide) (by decide)
  leaf := tagged small (List.mem_of_getElem? (i := 17) rfl)
  branchArea := foreign held (by decide) (by decide)
  branch := tagged small (List.mem_of_getElem? (i := 16) rfl)
  tweakArea := foreign held (by decide) (by decide)
  tweak := tagged small (List.mem_of_getElem? (i := 15) rfl)

/-- The reader and the test for OP_SUCCESS. -/
theorem tapLinked (small : pk.length ≤ 10000) :
    CoreTapscript.TapLinked permissions (tapMemory ctx coin items empty sig pk) :=
  ⟨helper small, tapCode small (List.mem_of_getElem? (i := 9) rfl) (by decide +kernel)⟩

/-- The objects of the call. -/
theorem tapPrepared (small : pk.length ≤ 10000) (outputs : SpentLimits ctx.spentOutputs)
    (witness : WitnessLimits items) (index : ctx.index < 2 ^ 32) :
    Prepared (tapMemory ctx coin items empty sig pk) coreAMD64TransactionCheckerSlot
      ctx.tx.body ctx.index coin items :=
  prepared (revealedData small outputs witness) witness index

/-- The transaction stays as it is. -/
theorem tapKeeps (small : pk.length ≤ 10000) (outputs : SpentLimits ctx.spentOutputs)
    (witness : WitnessLimits items) :
    Keeps Core.Legacy.region (Core.Legacy.image ctx.tx.body ctx.index coin)
      (tapMemory ctx coin items empty sig pk) := by
  have entry := (Verify.SequencePool.KeyHash.flagMemory.entry (sig := [])
    (carried (revealed ctx coin items)) empty .none (by decide) small).keep
  exact Core.LongUnlock.keeps fun a inside =>
    (entry a inside).trans (revealedKeeps outputs witness a inside)

/-- The witness of the input. -/
theorem tapInput (held : Reserved H (tapMemory ctx coin items empty sig pk))
    (small : pk.length ≤ 10000) (outputs : SpentLimits ctx.spentOutputs)
    (limits : WitnessLimits items) (index : ctx.index < 2 ^ 32) :
    Witness.WitnessInput permissions H stack (tapMemory ctx coin items empty sig pk) vectorAt
      rowsAt (rowsOf items) := by
  have h := tapPrepared (coin := coin) (empty := empty) (sig := sig) small outputs limits index
  have count := limits.count
  have size := rowsOf_length (items := items)
  have start : rowsAt.toNat = 0x3610000 := rfl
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

/-- The checker and the transaction as the ECDSA rules read them. -/
theorem tapWitnessSpending (small : pk.length ≤ 10000)
    (limits : Spend.TxLimits ctx.tx.body) (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63) (paid : ctx.amount = coin.output.value)
    (outputs : SpentLimits ctx.spentOutputs) (witness : WitnessLimits items)
    (held : Reserved H (tapMemory ctx coin items empty sig pk))
    (plain : ctx.cache = none := by rfl) :
    CheckSig.Spending permissions H lib stack (tapMemory ctx coin items empty sig pk) checkerAt
      coreAMD64TransactionCheckerSlot Core.Legacy.transaction cacheAt ctx version := by
  have keep := tapKeeps (coin := coin) (empty := empty) (sig := sig) small outputs witness
  have index : ctx.index < 2 ^ 32 := by
    have := limits.inputs
    omega
  have h := tapPrepared (coin := coin) (empty := empty) (sig := sig) small outputs witness index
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

/-- The checker and all objects behind it, as the Schnorr check reads them. -/
theorem tapSpending (small : pk.length ≤ 10000) (limits : Spend.TxLimits ctx.tx.body)
    (outputs : SpentLimits ctx.spentOutputs) (witness : WitnessLimits items)
    (count : ctx.spentOutputs.length = ctx.tx.body.inputs.val.length)
    (selected : ctx.tx.body.inputs.val[ctx.index]? = some input)
    (spent : ctx.spentOutputs[ctx.index]? = some out)
    (held : Reserved H (tapMemory ctx coin items empty sig pk))
    (plain : ctx.cache = none := by rfl) :
    CoreTaproot.Spending permissions H lib stack (tapMemory ctx coin items empty sig pk)
      (tapPlaces ctx) ctx input out := by
  have index : ctx.index < 2 ^ 32 := by
    have := limits.inputs
    obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp selected
    omega
  have h := tapPrepared (coin := coin) (empty := empty) (sig := sig) small outputs witness index
  have keep := tapKeeps (coin := coin) (empty := empty) (sig := sig) small outputs witness
  have layout := Core.Legacy.bodyAt (Core.Legacy.kept limits keep) limits
  have object := Core.Legacy.Object.loaded (ok := CheckSig.Held permissions H
    (tapMemory ctx coin items empty sig pk)) (z := (0#64, stack.2)) (sp := stack.1)
    (Core.Legacy.kept limits keep) limits fun a n lo hi => foreign held (by omega) (by omega)
  exact {
    checker := foreign (a := checkerAt) held (by decide) (by decide)
    checkerEven := (by decide : checkerAt.toNat % 8 = 0)
    first := h.method
    body := h.tx
    index := by
      erw [h.index]
      exact BitVec.setWidth_ofNat_of_le (by decide) _
    data := h.cache
    present := (by decide : cacheAt ≠ 0)
    entry := foreign (a := coreAMD64TransactionCheckerSlot + 8#64) held (by decide) (by decide)
    method := (tapField small (List.mem_of_getElem? (i := 13) rfl)).trans (by decide)
    verifyEntry := foreign (a := coreAMD64TransactionCheckerSlot + 56#64) held (by decide)
      (by decide)
    verifyEven := (by decide : (coreAMD64TransactionCheckerSlot + 56#64).toNat % 8 = 0)
    kind := .generic plain rfl
      ((tapField small (List.mem_of_getElem? (i := 14) rfl)).trans (by decide))
    transaction := by
      have operands := object.taproot (by decide) (by rw [layout.inputStart]; decide)
        (by erw [layout.outputStart]; decide) selected
      rw [layout.inputStart] at operands
      exact operands
    prepared := Core.TaprootLoader.prepared (revealedSpent small outputs) outputs
      (fun a n lo hi => foreign held (by omega) (by omega)) count spent
    texts := schnorrCode small
    secp := xonlyCode small
    slot := foreign held (by decide) (by decide)
    context := foreign held (by decide +kernel) (by decide +kernel)
    tagArea := foreign held (by decide) (by decide)
    tag := tagged small (List.mem_of_getElem? (i := 18) rfl) }

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
