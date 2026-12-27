import BtcLean.Impl.ISA.X86.ModelLateHashes

/-!
  # A caller of btcd without cached hashes for many inputs in the example on x86-64

  btcd's block validation passes nil for the cached hashes of a transaction without
  witness data, and it passes a fetcher that knows the output of every input. In the
  example this fetcher holds one record for each input. No two inputs spend the same
  outpoint.

  Checked claims:
  * The memory and the library of the example meet every premise about such a caller,
    for each transaction that fits in a block. The scripts of the spent outputs have at
    most 320 MiB together, and each one is smaller than a block.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.LedgerFixture (Around finder locks lookup)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Serialize

variable {body : TxBody} {i depth room : Nat} {input : TxIn} {sig pk : List UInt8}
  {items : List (List UInt8)} {flags : Script.Flags} {amount : Word} {f : Flags}
  {outs : List TxOut} {sc : Word}

/-- The longest message with the scripts of the spent outputs in the example. -/
def scriptsLimit : Nat := 5 * 2 ^ 26 + 2 ^ 19

/-- What NewEngine relies on contains the fetcher for all spent outputs. -/
private theorem around : Around shelf (Seen permissions (Lasting Relied old)) := fun x lo hi => by
  rw [show shelf.toNat = 0x7f8000000000 from rfl] at lo hi
  exact ⟨show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega, relied_high (by omega)⟩

/-- The records of the example have space for the spent outputs. -/
theorem shelf_room (l : Fits body i input sig pk) (every : outs.length = body.inputs.val.length)
    (long : (locks outs).flatten.length ≤ 5 * 2 ^ 26) : LedgerFixture.Room shelf outs :=
  ⟨by decide, by decide, every.trans_le l.bounds.inputs, long, by decide⟩

/-- The example has the supplies for a caller with the fetcher for all spent outputs. -/
theorem every_supplies (l : Fits body i input sig pk) (r : Room ledge items)
    (apart : (body.inputs.val.map TxIn.prevout).Nodup)
    (every : outs.length = body.inputs.val.length)
    (long : (locks outs).flatten.length ≤ 5 * 2 ^ 26)
    (short : ∀ out ∈ outs, out.scriptPubKey.code.val.length ≤ 4000000) :
    HashSupplies permissions linkedLibrary heap (Lasting Relied old)
      (stocked body i input sig pk items (.every outs)) costs.stack (fare lateLimit) lateLimit
      (fare scriptsLimit) scriptsLimit 0x2000 shelf (finder shelf) Services.searchAt
      (lookup body outs) outs := by
  have space := shelf_room l every long
  have there := given_shelved (m := Segment.loadWith (start body i input sig pk)
    (WitnessFixture.parts ledge body items)) (body := body) (size := word pk.length) space
  obtain ⟨spans, sized, -, same, -⟩ := stocked_posted (given := .every outs) l r
  have few := every.trans_le l.bounds.inputs
  refine hash_supplies l r (by decide) (by decide)
    ⟨(LedgerFixture.method_at space there around).1, (LedgerFixture.method_at space there
      around).2, by decide⟩ ?_ (LedgerFixture.found apart every)
    ((Spend.scripts_bytes (n := 5 * 2 ^ 26) ?_).trans ?_)
  · have run := Services.finds (A := arena) (H := heap) (depth := costs.stack)
      (fee := fare lateLimit) (most := lateLimit) (obj := finder shelf) (outs := outs)
      ⟨spans, sized.full, sized.short.trans (by decide)⟩ (LedgerFixture.tx_at space there around)
      (by rw [same]; exact every) fun k lt =>
        LedgerFixture.output_at space there around lt (by
          have := short _ (List.getElem_mem lt)
          rw [lateLimit]
          omega)
    rw [same] at run
    exact run.joined walled user (by decide)
  · exact long
  · rw [scriptsLimit]
    omega

/-- The example meets every premise about a caller without cached hashes. -/
theorem every_late (l : Fits body i input sig pk) (r : Room ledge items)
    (apart : (body.inputs.val.map TxIn.prevout).Nodup)
    (every : outs.length = body.inputs.val.length)
    (long : (locks outs).flatten.length ≤ 5 * 2 ^ 26)
    (short : ∀ out ∈ outs, out.scriptPubKey.code.val.length ≤ 4000000)
    (deep : costs.stack + 616 ≤ depth) (small : depth ≤ 2 ^ 40)
    (rich : 99 * 10 ^ 12 + room ≤ 8 * (0xf1fff800000 - 6081)) :
    HashesLate permissions linkedLibrary Relied (Lasting Relied old) respond heap
      (seat depth) room (stocked body i input sig pk items (.every outs))
      (asking flags i pk amount 0 sc) f old tls outs costs.stack (fare lateLimit) lateLimit
      (fare scriptsLimit) scriptsLimit Services.searchAt (lookup body outs) := by
  refine late_given l r (every_supplies l r apart every long short)
    (given_finder (shelf_room l every long)) (late_cost_le.trans ?_) deep small rich
  have few := l.bounds.outputs
  have less := every.trans_le l.bounds.inputs
  have fee : fare lateLimit = 33587236 := by decide
  have dear : fare scriptsLimit = 2688581668 := by decide
  rw [fee, dear]
  omega

end BtcLean.Impl.ISA.X86.Model
