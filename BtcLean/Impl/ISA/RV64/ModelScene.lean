import BtcLean.Impl.ISA.CachedHashes
import BtcLean.Impl.ISA.RV64.GoRuntime
import BtcLean.Impl.ISA.RV64.ModelImages
import BtcLean.Impl.ISA.Spend.TxBodyAt
import BtcLean.Script.Sighash.Taproot

/-!
  # The example transaction for btcd's script loop on RV64

  The example memory holds the linked binary, any transaction in range, the
  scripts and the witness of one input, and the eight cached hashes of the
  transaction. It also holds a fetcher that knows the spent output, and one that
  knows all spent outputs. The witness, the hashes and the fetchers lie above the
  stack. A signature cache lies behind the arena. Goroutines share its lock and
  its map, so they are in the gap that no routine relies on.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Spend.TxFixture (slots pool scriptPtr)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (inputCommitments)
open BtcLean.Script.Sighash.Taproot
open BtcLean.Serialize (encodeElems)

/-- An input of a transaction with the output that it spends. -/
structure Scene where
  /-- The transaction without its witnesses. -/
  body : TxBody
  /-- The index of the input. -/
  index : Nat
  /-- The input. -/
  input : TxIn
  /-- The script of the output. -/
  pk : List UInt8
  /-- The witness of the input. -/
  items : List (List UInt8)
  /-- The outputs that the inputs of the transaction spend. -/
  outs : List TxOut
  /-- Whether the caller gives NewEngine a signature cache. -/
  keeps : Bool := false

namespace Scene

/-- The script of the input. -/
def sig (c : Scene) : List UInt8 := c.input.scriptSig.code.val

/-- The address of the table of witness items. -/
def table : Word := 0xe0000000000000

/-- The address of the cached hashes. -/
def cache : Word := 0xe0000010000000

/-- The address of the first witness item. -/
def store : Word := 0xe0000010010000

/-- The address of the method table of the fetcher. -/
def purse : Word := 0xe0000010008000

/-- The three cached hashes of version zero and the five of Taproot. -/
def digests (c : Scene) : List (List UInt8) :=
  [Sha256.sha256d (encodeElems ((inputCommitments c.body).map Prod.fst)),
    Sha256.sha256d (encodeElems ((inputCommitments c.body).map Prod.snd)),
    Sha256.sha256d (encodeElems c.body.outputs.val), shaPrevouts (inputCommitments c.body),
    shaSequences (inputCommitments c.body), shaOutputs c.body.outputs.val,
    shaScriptPubKeys c.outs, shaAmounts c.outs]

/-- Every hash has 32 bytes. -/
theorem digests_length (c : Scene) : ∀ x ∈ c.digests, x.length = 32 := by
  simp [digests, shaPrevouts, shaSequences, shaOutputs, shaScriptPubKeys, shaAmounts,
    Sha256.sha256d_length, Sha256.sha256_length]

/-- The hashes in the order in which they are in memory. -/
def sums (c : Scene) : List UInt8 := c.digests.flatten

private theorem flatten_length : ∀ xs : List (List UInt8), (∀ x ∈ xs, x.length = 32) →
    xs.flatten.length = 32 * xs.length
  | [], _ => rfl
  | x :: xs, all => by
    have rest := flatten_length xs fun y mem => all y (.tail _ mem)
    rw [List.flatten_cons, List.length_append, all x (.head _), rest, List.length_cons]
    omega

/-- There are eight hashes. -/
theorem sums_length (c : Scene) : c.sums.length = 256 := flatten_length _ c.digests_length

/-- A hash is a part of the bytes in memory. -/
theorem sums_part (c : Scene) (k : Nat) (lt : k < c.digests.length) :
    (c.sums.drop (32 * k)).take 32 = c.digests[k] := by
  have all := c.digests_length
  unfold sums
  generalize c.digests = xs at lt all ⊢
  have before : (xs.take k).flatten.length = 32 * k := by
    rw [flatten_length _ fun x mem => all x (List.mem_of_mem_take mem), List.length_take]
    omega
  conv_lhs => rw [← List.take_append_drop k xs, List.flatten_append]
  rw [List.drop_left' before, List.drop_eq_getElem_cons lt, List.flatten_cons]
  exact List.take_left' (all _ (List.getElem_mem lt))

/-- The amount of the spent output. -/
def value (c : Scene) : Word := ((c.outs[c.index]?.map TxOut.value).getD 0).toBitVec

/-- The method table of the fetcher with its method in the fourth word, and behind it
the spent output. -/
def coin (c : Scene) (k : Nat) : Word :=
  if k = 3 then Runtime.fetchBase
  else if k = 4 then c.value
  else if k = 5 then 0x9000
  else if k = 6 ∨ k = 7 then word c.pk.length
  else 0

/-- A slice header with a length that is also the capacity. -/
def header (ptr : Word) (size k : Nat) : Word := if k = 0 then ptr else word size

/-- The address of the fetcher that knows all spent outputs. -/
def ledger : Word := 0xf0000000000000

/-- The address of the scripts of these outputs. -/
def scripts : Word := 0xf0000001000000

/-- The scripts of the spent outputs. -/
def locks (outs : List TxOut) : List (List UInt8) := outs.map (·.scriptPubKey.code.val)

/-- The spent outputs that the fetcher holds. It holds none if there are too many
or if their scripts are longer than 512 MiB together. -/
def known (c : Scene) : List TxOut :=
  if c.outs.length ≤ 2 ^ 15 ∧ (locks c.outs).flatten.length ≤ 2 ^ 29 then c.outs else []

/-- These outputs fit in the memory. -/
theorem known_small (c : Scene) :
    c.known.length ≤ 2 ^ 15 ∧ (locks c.known).flatten.length ≤ 2 ^ 29 := by
  unfold known
  split
  · assumption
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- The method table with the method in the fourth word, then the pointer to the
transaction, and then the records of the spent outputs. -/
def book (c : Scene) (k : Nat) : Word :=
  if k = 3 then Runtime.searchBase
  else if k = 4 then 0x2000
  else if k < 5 then 0
  else
    let j := (k - 5) / 4
    let lock := (locks c.known).getD j []
    if (k - 5) % 4 = 0 then ((c.known[j]?.map TxOut.value).getD 0).toBitVec
    else header (scriptPtr scripts (locks c.known) j) lock.length ((k - 5) % 4 - 1)

/-- The address of the signature cache. Its lock fills the last 24 bytes of the
gap behind the arena. -/
def keeper : Word := 0x70000000000fe8

/-- The address of the map of the signature cache. It also lies in the gap. -/
def entries : Word := 0x70000000000040

/-- The signature cache that the caller gives NewEngine, or nil. -/
def signer (c : Scene) : Word := bif c.keeps then keeper else 0

/-- The stack bound of the goroutine. The byte that the hash functions set in the
goroutine lies below it. -/
def limit : Word := 0x80000000001000

/-- The witness: the slice in the record of the input, the two fields of the
signature cache behind its lock, the stack bound of the goroutine, the table of
the items, the cached hashes, the first fetcher and the items. The second fetcher
and the scripts of its outputs follow. The fields of the signature cache are the
address of the map and the largest number of its entries. -/
def witness (c : Scene) : List Segment :=
  [slots 0x4040 3 (header table c.items.length),
    slots (keeper + 24) 2 (fun k => if k = 0 then entries else 50000),
    .field (thread + 16) limit, slots table (3 * c.items.length) (fun k =>
      header (scriptPtr store c.items (k / 3)) (c.items.getD (k / 3) []).length (k % 3)),
    .image cache (c.sums.map UInt8.toBitVec).toArray, slots purse 8 c.coin,
    pool store c.items, slots ledger (5 + 4 * c.known.length) c.book, pool scripts (locks c.known)]

/-- The memory without the witness. -/
def plain (c : Scene) : Memory := fun x =>
  if x.toNat < 0x4000000 then
    Spend.TxFixture.memory c.body c.index c.input c.sig c.pk segments x
  else 0

/-- The memory before NewEngine starts. -/
def start (c : Scene) : Memory := Segment.loadWith c.plain c.witness

end Scene

end BtcLean.Impl.ISA.RV64.Model
