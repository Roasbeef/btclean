import BtcLean.Impl.ISA.CachedHashes
import BtcLean.Impl.ISA.RV64.ModelImages
import BtcLean.Impl.ISA.Spend.TxBodyAt

/-!
  # The example transaction for btcd's script loop on RV64

  The example memory holds the linked binary, any transaction in range, the
  scripts and the witness of one input, and the three cached hashes of the
  transaction. The witness lies above the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Spend.TxFixture (slots pool scriptPtr)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (inputCommitments)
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

namespace Scene

/-- The script of the input. -/
def sig (c : Scene) : List UInt8 := c.input.scriptSig.code.val

/-- The address of the table of witness items. -/
def table : Word := 0x800000000000

/-- The address of the cached hashes. -/
def cache : Word := 0x800000010000

/-- The address of the first witness item. -/
def store : Word := 0x800000020000

/-- The three cached hashes. -/
def sums (c : Scene) : List UInt8 :=
  Sha256.sha256d (encodeElems ((inputCommitments c.body).map Prod.fst)) ++
    (Sha256.sha256d (encodeElems ((inputCommitments c.body).map Prod.snd)) ++
      Sha256.sha256d (encodeElems c.body.outputs.val))

/-- A slice header with a length that is also the capacity. -/
def header (ptr : Word) (size k : Nat) : Word := if k = 0 then ptr else word size

/-- The witness: the slice in the record of the input, the table of the items,
the cached hashes and the items. -/
def witness (c : Scene) : List Segment :=
  [slots 0x4040 3 (header table c.items.length),
    slots table (3 * c.items.length) (fun k =>
      header (scriptPtr store c.items (k / 3)) (c.items.getD (k / 3) []).length (k % 3)),
    .image cache (c.sums.map UInt8.toBitVec).toArray, pool store c.items]

/-- The memory without the witness. -/
def plain (c : Scene) : Memory := fun x =>
  if x.toNat < 0x4000000 then
    Spend.TxFixture.memory c.body c.index c.input c.sig c.pk segments x
  else 0

/-- The memory before NewEngine starts. -/
def start (c : Scene) : Memory := Segment.loadWith c.plain c.witness

end Scene

end BtcLean.Impl.ISA.RV64.Model
