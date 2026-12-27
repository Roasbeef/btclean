import BtcLean.Impl.ISA.RV64.ModelCoins
import BtcLean.Impl.ISA.RV64.ModelEngine
import BtcLean.Impl.ISA.RV64.ModelStack

/-!
  # The example memory in the middle of a script path spend on RV64

  btcd has left the first two scripts and has put the leaf script behind them.
  The engine refers to the transaction, to the cached hashes and to a table with
  the spent output. The record of the script path has the annex, the leaf hash
  and the signature budget. The witness of the scene has the stack items, the
  leaf script, the control block and the annex.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Spend.TxFixture (slots scriptPtr)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A script path spend of the input of a scene. -/
structure Path where
  /-- The transaction, the scripts and the witness. -/
  scene : Scene
  /-- The flags. -/
  flags : Script.Flags
  /-- The witness items for the stack, with the top of the stack last. -/
  args : List (List UInt8)
  /-- The leaf script. -/
  script : List UInt8
  /-- The control block. -/
  control : List UInt8
  /-- The annex. -/
  annex : Option (List UInt8)
  /-- The hash of the leaf. -/
  leaf : Hash256
  /-- The signature budget. -/
  budget : Nat
  /-- The amount of the spent output. -/
  amount : Word
  /-- The return address of the loop. -/
  link : Word

/-- The first `n` bytes of a word in memory. -/
def piece (a : Word) (n : Nat) (v : Word) : Segment :=
  ⟨a, n, fun j => (v >>> (8 * j)).truncate 8⟩

namespace Path

/-- The witness of the input. -/
def items (P : Path) : List (List UInt8) :=
  P.args ++ P.script :: P.control :: P.annex.toList

/-- The address of the leaf script. -/
def text (P : Path) : Word := scriptPtr Scene.store P.items P.args.length

/-- The address of the record of the script path. -/
def tap : Word := spot 6079

/-- The address of the table of spent outputs. It has room for every input, and
btcd fills only the entry of the checked one. -/
def table : Word := 0x72000000000000

/-- The word `k` of the engine. The engine is at the start of its third script. -/
def word (P : Path) (k : Nat) : Word :=
  if k = 0 then Spend.flagWord P.flags
  else if k ≤ 8 then readLE P.scene.start (0x2000 + BitVec.ofNat 64 (8 * (k - 1))) 8
  else if k = 9 then Tokenizer.word P.scene.index
  else if k = 12 then Scene.cache
  else if k = 13 then table
  else if k = 14 ∨ k = 15 then Tokenizer.word P.scene.body.inputs.val.length
  else if k = 16 then spot 6070
  else if k = 17 ∨ k = 18 then 3
  else if k = 19 then 2
  else if k = 22 then P.text
  else if k = 23 ∨ k = 24 then Tokenizer.word P.script.length
  else if k = 26 then 0xffffffff
  else if k = 36 then spot 61
  else if k = 37 then Tokenizer.word P.args.length
  else if k = 38 then Tokenizer.word 1003
  else if k = 40 then spot 3070
  else if k = 42 then Tokenizer.word 1000
  else if k = 48 then 1
  else if k = 49 then 0x9002
  else if k = 50 ∨ k = 51 then 32
  else if k = 52 then P.amount
  else if k = 53 then tap
  else 0

/-- The word `k` of the main stack. Each item has a slice header. -/
def row (P : Path) (k : Nat) : Word :=
  Scene.header (scriptPtr Scene.store P.items (k / 3)) (P.items.getD (k / 3) []).length (k % 3)

/-- The word `k` of the list of the three scripts. -/
def list (P : Path) (k : Nat) : Word :=
  if k / 3 = 0 then Scene.header 0xc000 P.scene.sig.length (k % 3)
  else if k / 3 = 1 then Scene.header 0x9000 P.scene.pk.length (k % 3)
  else Scene.header P.text P.script.length (k % 3)

/-- The word `k` of the slice of the annex. -/
def last (P : Path) (k : Nat) : Word :=
  P.annex.elim 0 fun a =>
    Scene.header (scriptPtr Scene.store P.items (P.args.length + 2)) a.length k

/-- The engine with its objects, the table of spent outputs, and the two words of
the frame of the loop: its return address and the engine as its argument. -/
def parts (P : Path) : List Segment :=
  [slots (spot 0) 55 P.word, slots (spot 61) (3 * P.args.length) P.row,
    slots (spot 6070) 9 P.list, slots tap 3 P.last, piece (tap + 24) 4 0xffffffff,
    .image (tap + 28) (P.leaf.bytes.map UInt8.toBitVec).toArray,
    piece (tap + 60) 4 (Tokenizer.word P.budget), piece (tap + 64) 8 0,
    slots table P.scene.body.inputs.val.length fun k =>
      if k = P.scene.index then Scene.record else 0,
    .field old P.link, .field (old + 32) (spot 0)]

/-- The memory at the entry of Step for the first opcode of the leaf script. The
first 6088 words of the arena are in use. -/
def memory (P : Path) : Memory := arena.settle (Segment.loadWith P.scene.start P.parts) 6088

end Path

end BtcLean.Impl.ISA.RV64.Model
