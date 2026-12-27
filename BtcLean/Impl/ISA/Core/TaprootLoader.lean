import BtcLean.Impl.ISA.Core.Bip341.Prepared
import BtcLean.Impl.ISA.Core.SpentLimits
import BtcLean.Impl.ISA.Core.WitnessLoader

/-!
  # The data of a Taproot spend in one concrete memory

  The BIP341 hashes in the prepared object cover all spent outputs. The
  loader adds these hashes and the vector of the spent outputs to the checker
  and the witness.

  Checked claims:
  * The parts do not overlap each other or the parts of the checker and the
    witness.
  * A memory that holds the parts has the prepared object for every input of
    the transaction.
-/

namespace BtcLean.Impl.ISA.Core.TaprootLoader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Bip341 (Prepared)
open BtcLean.Impl.ISA.Core.Legacy (Installed array buffers dataAt entry outputAt outputByte
  reserve_spec)
open BtcLean.Impl.ISA.Core.WitnessLoader (WitnessLimits bytesAt cacheAt checkerAt dataParts itemsAt
  rowsAt vectorAt)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Spend.TxFixture (pool)
open BtcLean.Impl.ISA.StackBlock (Foreign)
open BtcLean.Impl.ISA.Tokenizer (Keeps word)
open BtcLean.Script.Sighash (inputCommitments)
open BtcLean.Script.Sighash.Taproot

set_option maxRecDepth 65536

variable {m : Memory} {slot : Word} {body : TxBody} {i n : Nat} {coin : Coin} {out : TxOut}
  {outs : List TxOut} {items : List (List UInt8)} {ok : Word → Prop} {z : Word × Nat} {sp : Word}

/-- The records of the spent outputs. -/
def spentAt : Word := 0x3500000

/-- The locking scripts of the spent outputs. -/
def scriptsAt : Word := 0x3540000

/-- The locking scripts in the order of the inputs. -/
def scripts (outs : List TxOut) : List (List UInt8) :=
  outs.map fun x => x.scriptPubKey.code.val

/-- The spent outputs and the BIP341 hashes with their flags. -/
def spentParts (body : TxBody) (outs : List TxOut) : List Segment :=
  [array spentAt 40 outs fun i => outputByte (dataAt scriptsAt (scripts outs) i),
    pool scriptsAt (buffers (scripts outs)),
    bytesAt cacheAt (shaPrevouts (inputCommitments body)),
    bytesAt (cacheAt + 32) (shaSequences (inputCommitments body)),
    bytesAt (cacheAt + 64) (shaOutputs body.outputs.val),
    bytesAt (cacheAt + 96) (shaAmounts outs), bytesAt (cacheAt + 128) (shaScriptPubKeys outs),
    bytesAt (cacheAt + 160) [1], .field (cacheAt + 264) spentAt,
    .field (cacheAt + 272) (entry spentAt 40 outs.length),
    .field (cacheAt + 280) (entry spentAt 40 outs.length), bytesAt (cacheAt + 288) [1]]

private theorem poolSize (limits : SpentLimits outs) :
    (buffers (scripts outs)).flatten.length ≤ 0x60000 := by
  have size := Legacy.buffers_length (scripts outs)
  have count := limits.count
  have total : (scripts outs).flatten.length ≤ 2 ^ 18 := limits.total
  have same : (scripts outs).length = outs.length := by simp [scripts]
  omega

/-- The data do not overlap. -/
theorem spentOrdered (limits : SpentLimits outs) :
    Segment.ordered 0 (spentParts body outs) = true := by
  have count := limits.count
  have size := poolSize limits
  have literal (v : Nat) : (OfNat.ofNat v : Word).toNat = v % 2 ^ 64 := rfl
  simp only [spentParts, bytesAt, spentAt, scriptsAt, cacheAt,
    shaPrevouts, shaSequences, shaOutputs, shaAmounts, shaScriptPubKeys, Segment.ordered,
    Bool.and_eq_true, decide_eq_true_eq, Segment.field, array, pool, Segment.image,
    List.size_toArray, List.length_map, Sha256.sha256_length, List.length_singleton,
    BitVec.toNat_add, literal, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd]
  split_ands <;> first | trivial | omega

/-- All data lie in these three ranges. -/
theorem spentPlace (limits : SpentLimits outs) :
    ∀ s ∈ spentParts body outs,
      0x3500000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x3600000 ∨
      0x3600200 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x36002a1 ∨
      0x3600308 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x3600321 := by
  have count := limits.count
  have size := poolSize limits
  have literal (v : Nat) : (OfNat.ofNat v : Word).toNat = v % 2 ^ 64 := rfl
  simp only [spentParts, bytesAt, spentAt, scriptsAt, cacheAt,
    shaPrevouts, shaSequences, shaOutputs, shaAmounts, shaScriptPubKeys, List.forall_mem_cons,
    Segment.field, array, pool, Segment.image, List.size_toArray, List.length_map,
    Sha256.sha256_length, List.length_singleton, BitVec.toNat_add, literal, Nat.reducePow,
    Nat.reduceMod, Nat.reduceAdd]
  split_ands <;> first | (intro s mem; cases mem) | omega

/-- The checker and the witness lie outside them. -/
theorem dataOutside (limits : WitnessLimits items) :
    ∀ s ∈ dataParts slot body i coin items,
      0x3600000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x3600200 ∨
      0x36002a1 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x3600308 ∨
      0x3600321 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x4000000 := by
  have count := limits.count
  have total := limits.total
  have size := Legacy.buffers_length items
  have literal (v : Nat) : (OfNat.ofNat v : Word).toNat = v % 2 ^ 64 := rfl
  simp only [dataParts, bytesAt, checkerAt, vectorAt, cacheAt, rowsAt, itemsAt,
    List.forall_mem_cons, Segment.field, Legacy.field32, array, pool, Segment.image,
    List.size_toArray, List.length_map, Sha256.sha256d_length, List.length_singleton,
    BitVec.toNat_add, literal, Nat.reducePow, Nat.reduceMod, Nat.reduceAdd]
  split_ands <;> first | (intro s mem; cases mem) | omega

/-- The caller's memory with the data of the spend over another memory. -/
def spentMemory (m : Memory) (body : TxBody) (outs : List TxOut) : Memory :=
  Segment.loadWith m (spentParts body outs)

/-- The data are there. -/
theorem spentInstalled (limits : SpentLimits outs) :
    Installed (spentMemory m body outs) (spentParts body outs) :=
  fun _ mem => Segment.installedWith (spentOrdered limits) mem

/-- The checker and the witness stay. -/
theorem dataInstalled (held : Installed m (dataParts slot body i coin items))
    (limits : SpentLimits outs) (witness : WitnessLimits items) :
    Installed (spentMemory m body outs) (dataParts slot body i coin items) := by
  intro s mem j lt
  have place := dataOutside witness s mem
  refine (Segment.outsideWith fun t other => ?_).trans (held s mem j lt)
  have := spentPlace limits t other
  rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The transaction stays too. -/
theorem txKept {image : Memory} (keep : Keeps Legacy.region image m) (limits : SpentLimits outs) :
    Keeps Legacy.region image (spentMemory m body outs) := by
  intro a inside
  refine (Segment.outsideWith fun t other => ?_).trans (keep a inside)
  have := spentPlace limits t other
  unfold Legacy.region at inside
  rw [BitVec.toNat_sub]
  omega

/-- The bytes of a listed list. -/
private theorem listed (h : Installed m (spentParts body outs)) {a : Word}
    {bytes : List UInt8} (fits : bytes.length < 2 ^ 64)
    (mem : bytesAt a bytes ∈ spentParts body outs) :
    ShaReply.argument m a (word bytes.length) = bytes :=
  ShaReply.reads rfl fits fun j lt => by
    refine (h _ mem j (by simpa [bytesAt, Segment.image] using lt)).trans ?_
    simp [bytesAt, Segment.image, lt]

/-- A flag of one byte is set. -/
private theorem flag (h : Installed m (spentParts body outs)) {a : Word}
    (mem : bytesAt a [1] ∈ spentParts body outs) : readLE m a 1 = 1 := by
  have byte := h _ mem 0 Nat.one_pos
  have same : m a = 1#8 := (congrArg _ (BitVec.add_zero _).symm).trans byte
  simp only [readLE, BitVec.add_zero, same]
  decide

/-- The record of a spent output and its script. -/
private theorem record (h : Installed m (spentParts body outs)) (limits : SpentLimits outs)
    (held : ∀ (a : Word) (n : Nat), 0x3500000 ≤ a.toNat → a.toNat + n ≤ 0x4000000 →
      Foreign ok z sp a n) (get : outs[i]? = some out) :
    (entry spentAt 40 i).toNat = 0x3500000 + 40 * i ∧
      Bip143.OutputRow ok z sp m (entry spentAt 40 i) (dataAt scriptsAt (scripts outs) i) out := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp get
  have count := limits.count
  have total : (scripts outs).flatten.length ≤ 2 ^ 18 := limits.total
  have size := poolSize limits
  have start : spentAt.toNat = 0x3500000 := rfl
  have base : scriptsAt.toNat = 0x3540000 := rfl
  have loc : (entry spentAt 40 i).toNat = 0x3500000 + 40 * i := by
    rw [entry, word, BitVec.toNat_add, BitVec.toNat_ofNat, start]
    omega
  have idx : i < (scripts outs).length := by simpa [scripts] using lt
  have same : (scripts outs)[i] = outs[i].scriptPubKey.code.val := by simp [scripts]
  obtain ⟨fits, range⟩ := Legacy.dataRange h (base := scriptsAt) (Segment.listed (i := 1) rfl)
    (by omega) (by omega) idx
  rw [same] at fits range
  have room := (reserve_spec outs[i].scriptPubKey.code.val.length).1
  have low : 0x3540000 ≤ (dataAt scriptsAt (scripts outs) i).toNat := by
    have most : ((buffers (scripts outs)).take i).flatten.length ≤
        (buffers (scripts outs)).flatten.length := (List.take_sublist _ _).flatten.length_le
    rw [dataAt, Spend.TxFixture.scriptPtr, word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨value, form, -⟩ := outputAt range.bound
    (h.entryAt (Segment.listed (i := 0) rfl : array spentAt 40 outs _ ∈ _) lt)
  refine ⟨loc, held _ _ (by omega) (by omega), value, ?_, range.bound,
    held _ _ (by omega) (by omega), ShaReply.reads rfl (by have := range.bound; omega)
      range.contents⟩
  unfold Storage at form
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at form
  exact form

/-- The prepared object for the input that spends `out`. -/
theorem prepared (h : Installed m (spentParts body outs)) (limits : SpentLimits outs)
    (held : ∀ (a : Word) (n : Nat), 0x3500000 ≤ a.toNat → a.toNat + n ≤ 0x4000000 →
      Foreign ok z sp a n) (count : outs.length = body.inputs.val.length)
    (get : outs[i]? = some out) :
    Prepared ok z sp m cacheAt (entry spentAt 40 i) (dataAt scriptsAt (scripts outs) i) i body outs
      out := by
  obtain ⟨loc, row⟩ := record h limits held get
  have hash (a : Word) (bytes : List UInt8) (size : bytes.length = 32)
      (mem : bytesAt a bytes ∈ spentParts body outs) :
      ShaReply.argument m a 32#64 = bytes := by
    have := listed h (by omega) mem
    rwa [size] at this
  exact {
    area := held _ _ (by decide) (by decide)
    even := by decide
    ready := flag h (a := cacheAt + 160) (by simp [spentParts])
    spent := flag h (a := cacheAt + 288) (by simp [spentParts])
    prevouts := hash cacheAt _ (Sha256.sha256_length _) (by simp [spentParts])
    sequences := hash (cacheAt + 32) _ (Sha256.sha256_length _) (by simp [spentParts])
    outputs := hash (cacheAt + 64) _ (Sha256.sha256_length _) (by simp [spentParts])
    amounts := hash (cacheAt + 96) _ (Sha256.sha256_length _) (by simp [spentParts])
    scripts := hash (cacheAt + 128) _ (Sha256.sha256_length _) (by simp [spentParts])
    count := count
    signed := get
    rows := by
      rw [h.wordAt (p := cacheAt + 264#64) (v := spentAt) (Segment.listed (i := 8) rfl)]
      rfl
    rowEven := by omega
    record := row }

end BtcLean.Impl.ISA.Core.TaprootLoader
