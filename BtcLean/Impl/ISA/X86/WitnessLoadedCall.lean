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
open BtcLean.Impl.ISA.Core.Legacy (Installed array buffers dataAt field32 reserve reserve_spec
  transaction)
open BtcLean.Impl.ISA.Spend.TxFixture (pool)
open BtcLean.Impl.ISA.Tokenizer (Keeps word)
open BtcLean.Script (SigVersion SpendContext)
open Verify.SequencePool (permissions imageIndex readable)
open Verify.SequencePool.KeyHash (flagMemory)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {lib : Library} {m : Memory} {flags : Script.Flags}
  {f : Flags} {empty : Bool} {sig pk : List UInt8} {items : List (List UInt8)} {k : Nat}
  {ctx : SpendContext} {coin : Coin} {version : SigVersion}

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
abbrev witnessMemory (ctx : SpendContext) (coin : Coin) (items : List (List UInt8)) (empty : Bool)
    (sig pk : List UInt8) : Memory :=
  flagMemory (carried (witnessed ctx.tx.body ctx.index coin items)) empty sig pk

/-- The items in the vector. -/
def rowsOf (items : List (List UInt8)) : List StackRow :=
  items.mapIdx fun i item => ⟨dataAt itemsAt items i, reserve item.length, item⟩

/-- The items are those of the witness. -/
theorem rowsOf_bytes : (rowsOf items).map StackRow.bytes = items := by
  refine List.ext_getElem (by simp [rowsOf]) fun i _ _ => ?_
  simp [rowsOf]

/-- There is one header for each item. -/
theorem rowsOf_length : (rowsOf items).length = items.length := by simp [rowsOf]

/-- An address in the area of the items or before it. -/
private theorem rowPlace (limits : WitnessLimits items) {i : Nat} (lt : i < items.length) :
    (dataAt itemsAt items i).toNat + reserve items[i].length ≤ 0x4000000 ∧
      0x3700000 ≤ (dataAt itemsAt items i).toNat := by
  have total := limits.total
  have count := limits.count
  have size := Core.Legacy.buffers_length items
  have base : itemsAt.toNat = 0x3700000 := rfl
  have fits := (Core.Legacy.dataRange (m := fun x => (pool itemsAt (buffers items)).byte
    (x - itemsAt).toNat) (ls := [pool itemsAt (buffers items)]) (base := itemsAt)
    (fun seg mem j lt => by
      obtain rfl := List.mem_singleton.mp mem
      dsimp only
      have small : (pool itemsAt (buffers items)).size = (buffers items).flatten.length := by
        rw [pool, RV64.EngineWitness.Segment.image, List.size_toArray, List.length_map]
      rw [show (pool itemsAt (buffers items)).start = itemsAt from rfl, BitVec.add_comm,
        BitVec.add_sub_cancel, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    (List.mem_singleton_self _) (by omega) total lt).1
  have most : ((buffers items).take i).flatten.length ≤ (buffers items).flatten.length :=
    (List.take_sublist _ _).flatten.length_le
  refine ⟨by omega, ?_⟩
  rw [dataAt, Spend.TxFixture.scriptPtr, word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The vector holds the items. -/
theorem headers (h : Installed m (dataParts ctx.tx.body ctx.index coin items))
    (limits : WitnessLimits items) : RowsAt m rowsAt (rowsOf items) := by
  intro i lt
  have lt' : i < items.length := by rwa [rowsOf_length] at lt
  have total := limits.total
  have count := limits.count
  have size := Core.Legacy.buffers_length items
  have base : itemsAt.toNat = 0x3700000 := rfl
  have place := rowPlace limits lt'
  have spec := reserve_spec items[i].length
  have each := limits.each items[i] (List.getElem_mem lt')
  have listed : array rowsAt 24 items (rowByte items) ∈ dataParts ctx.tx.body ctx.index coin items
    := by simp [dataParts]
  have at_ := h.entryAt listed lt'
  have range := (Core.Legacy.dataRange h (base := itemsAt) (by simp [dataParts]) (by omega) total
    lt').2
  have row : (rowsOf items)[i] = ⟨dataAt itemsAt items i, reserve items[i].length, items[i]⟩ := by
    simp [rowsOf]
  rw [row]
  have read (o : Nat) (v : Word) (bytes : ∀ j < 8, rowByte items i items[i] (o + j) =
      (v >>> (8 * j)).truncate 8) (fit : o + 8 ≤ 24) :
      readLE m (rowsAt + word (24 * i) + word o) 8 = v :=
    Core.Legacy.Field.read8 fun j lt => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (at_ (o + j) (by omega)).trans (bytes j lt)
  refine {
    first := by simpa using read 0 (dataAt itemsAt items i) (fun j lt => by
      simp [rowByte, lt]) (by decide)
    last := read 8 (dataAt itemsAt items i + word items[i].length) (fun j lt => by
      rw [rowByte, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left])
      (by decide)
    stop := read 16 (dataAt itemsAt items i + word (reserve items[i].length)) (fun j lt => by
      rw [rowByte, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left])
      (by decide)
    fits := spec.1
    small := by dsimp only; omega
    null := ⟨fun zero => by dsimp only at zero; omega, fun zero => by
      dsimp only at zero
      rw [zero] at place
      exact absurd place.2 (by decide)⟩
    data := ShaReply.reads rfl (by dsimp only; omega) range.contents }

/-- The witness of the input. -/
theorem witnessInput (held : Reserved H (witnessMemory ctx coin items empty sig pk))
    (small : pk.length ≤ 10000) (limits : WitnessLimits items) :
    Witness.WitnessInput permissions H stack (witnessMemory ctx coin items empty sig pk) vectorAt
      rowsAt (rowsOf items) := by
  have h := dataInstalled (empty := empty) (sig := sig) (body := ctx.tx.body) (i := ctx.index)
    (coin := coin) small limits
  have count := limits.count
  have size := rowsOf_length (items := items)
  have start : rowsAt.toNat = 0x3610000 := rfl
  have place (row : StackRow) (mem : row ∈ rowsOf items) :
      row.ptr.toNat + row.bytes.length ≤ 0x4000000 ∧ 0x3700000 ≤ row.ptr.toNat := by
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
    have lt' : i < items.length := by rwa [size] at lt
    have := rowPlace limits lt'
    have := (reserve_spec items[i].length).1
    simp only [rowsOf, List.getElem_mapIdx]
    omega
  exact {
    read := readable (a := vectorAt) (by decide)
    own := held.owned (a := vectorAt) (by decide)
    away := apart (a := vectorAt) (.inr (by decide)) (by decide)
    first := h.wordAt (by simp [dataParts])
    last := by
      rw [size]
      exact h.wordAt (p := vectorAt + 8) (by simp [dataParts])
    items := {
      headers := headers h limits
      few := by omega
      read := readable (by omega)
      owned := held.owned (by omega)
      away := apart (.inr (by rw [start]; decide)) (by omega)
      rowRead := fun row mem => readable (by have := place row mem; omega)
      rowOwned := fun row mem => held.owned (by have := place row mem; omega)
      rowAway := fun row mem => apart (.inr (by have := place row mem; omega))
        (by have := place row mem; omega) } }

/-- The checker and the transaction. -/
theorem spending (small : pk.length ≤ 10000) (short : sig.length ≤ 3840)
    (limits : Spend.TxLimits ctx.tx.body) (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63) (paid : ctx.amount = coin.output.value)
    (witness : WitnessLimits items)
    (held : Reserved H (witnessMemory ctx coin items empty sig pk)) :
    CheckSig.Spending permissions H stack (witnessMemory ctx coin items empty sig pk) checkerAt
      coreAMD64TransactionCheckerSlot Core.Legacy.transaction cacheAt ctx version := by
  have h := dataInstalled (empty := empty) (sig := sig) (body := ctx.tx.body) (i := ctx.index)
    (coin := coin) small witness
  have entry := (Verify.SequencePool.KeyHash.flagMemory.entry
    (carried (witnessed ctx.tx.body ctx.index coin items)) empty .none short small).keep
  have keep : Keeps Core.Legacy.region (Core.Legacy.image ctx.tx.body ctx.index coin)
      (witnessMemory ctx coin items empty sig pk) := fun a inside =>
    (entry a inside).trans (witnessedKeeps witness a inside)
  have index : ctx.index < 2 ^ 32 := by
    have := limits.inputs
    omega
  have value : readLE (witnessMemory ctx coin items empty sig pk) (checkerAt + 24#64) 8 =
      coin.output.value.toBitVec := h.wordAt (p := checkerAt + 24) (by simp [dataParts])
  have hash (a : Word) (bytes : List UInt8) (size : bytes.length = 32)
      (listed : bytesAt a bytes ∈ dataParts ctx.tx.body ctx.index coin items) :
      ShaReply.argument (witnessMemory ctx coin items empty sig pk) a 32#64 = bytes :=
    ShaReply.reads (by rw [size]) (by omega) fun j lt => by
      refine (h _ listed j (by simpa [bytesAt, RV64.EngineWitness.Segment.image] using lt)).trans ?_
      simp [bytesAt, RV64.EngineWitness.Segment.image, lt]
  exact {
    object := {
      read := readable (a := checkerAt) (by decide)
      own := held.owned (a := checkerAt) (by decide)
      away := apart (a := checkerAt) (.inr (by decide)) (by decide)
      method := h.wordAt (p := checkerAt) (by simp [dataParts])
      tx := h.wordAt (p := checkerAt + 8) (by simp [dataParts])
      index := Core.Legacy.Field.readNat (h (field32 (checkerAt + 20) (word ctx.index))
        (by simp [dataParts])) index
      amount := by rwa [value]
      cache := h.wordAt (p := checkerAt + 32) (by simp [dataParts])
      entryRead := readable (by decide)
      entryOwn := held.owned (by decide)
      entryAway := apart (.inr (by decide)) (by decide)
      entry := field (j := imageIndex (coreAMD64TransactionCheckerSlot + 48)) small rfl
        (by decide) }
    transaction := Core.Legacy.Object.loaded (Core.Legacy.kept limits keep) limits
      fun a n lo hi => foreign held (by omega) (by omega)
    valid := valid
    amount := fun _ => value.trans (by rw [paid])
    cached := fun _ => {
      some := by decide
      area := foreign held (by decide) (by decide)
      ready := by
        have byte := h (bytesAt (cacheAt + 257) [1]) (by simp [dataParts]) 0 (by decide)
        have same : (witnessMemory ctx coin items empty sig pk) (cacheAt + 257#64) = 1#8 :=
          (congrArg _ (BitVec.add_zero _).symm).trans byte
        simp only [readLE, BitVec.add_zero, same]
        decide
      prevouts := hash (cacheAt + 161) _ (Sha256.sha256d_length _) (by simp [dataParts])
      sequences := hash (cacheAt + 193) _ (Sha256.sha256d_length _) (by simp [dataParts])
      outputs := hash (cacheAt + 225) _ (Sha256.sha256d_length _) (by simp [dataParts]) }
    one := image (j := imageIndex coreAMD64LegacyOneBase) small rfl (by decide +kernel)
    oneRange := foreign held (by decide) (by decide)
    secp := {
      mapped := curve small
      slotOwn := held.owned (by decide)
      slotAway := apart (.inr (by decide)) (by decide)
      own := held.owned (by decide +kernel)
      away := apart (.inr (by decide +kernel)) (by decide +kernel) } }

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
