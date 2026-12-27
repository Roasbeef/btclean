import BtcLean.Impl.ISA.GoBumpStrict
import BtcLean.Impl.ISA.LoopList
import BtcLean.Impl.ISA.MultisigScene
import BtcLean.Impl.ISA.RV64.ModelMemory

/-!
  # The engine in the example memory on RV64

  The arena of the example starts with the objects that NewEngine makes: the
  engine, the list of its two scripts and the arrays of both stacks. Their
  contents depend on the flags and on the two scripts.

  Checked claims:
  * Every aligned part of a word of the engine and of the list has its value.
  * The code, the constants, the transaction and the witness are still there.
  * The records of the allocator are valid.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (Scripts)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- An engine for the input of a scene. -/
structure Board where
  /-- The transaction, the scripts and the witness. -/
  scene : Scene
  /-- The flags. -/
  flags : Script.Flags
  /-- The engine has the mark of a P2SH output. -/
  mark : Bool
  /-- The input script is empty, and the engine starts at the output script. -/
  late : Bool
  /-- The version of the witness program. -/
  version : Nat
  /-- The address of the witness program, or zero. -/
  prog : Word
  /-- The number of bytes of the witness program. -/
  size : Nat
  /-- The amount of the spent output. -/
  amount : Word

/-- The address of the word `k` of the arena. -/
def spot (k : Nat) : Word := word (0x4000000 + 8 * k)

namespace Board

/-- The two scripts. -/
def pair (b : Board) : Scripts := fun i =>
  if i = 0 then (b.scene.sig, 0xc000, b.scene.sig.length)
  else (b.scene.pk, 0x9000, b.scene.pk.length)

/-- The index of the first script. -/
def first (b : Board) : Nat := bif b.late then 1 else 0

/-- The word `k` of the engine and of the list of scripts behind it. -/
def word (b : Board) (k : Nat) : Word :=
  if k = 0 then Spend.flagWord b.flags
  else if k ≤ 8 then readLE b.scene.start (0x2000 + BitVec.ofNat 64 (8 * (k - 1))) 8
  else if k = 9 then Tokenizer.word b.scene.index
  else if k = 10 then bif b.mark then 0x10000 else 0
  else if k = 12 then Scene.cache
  else if k = 16 then spot 55
  else if k = 17 ∨ k = 18 then 2
  else if k = 19 then Tokenizer.word b.first
  else if k = 22 then (b.pair b.first).2.1
  else if k = 23 ∨ k = 24 then Tokenizer.word (b.pair b.first).1.length
  else if k = 26 then 0xffffffff
  else if k = 36 then spot 61
  else if k = 38 then Tokenizer.word 1003
  else if k = 40 then spot 3070
  else if k = 42 then Tokenizer.word 1000
  else if k = 48 then Tokenizer.word b.version
  else if k = 49 then b.prog
  else if k = 50 ∨ k = 51 then Tokenizer.word b.size
  else if k = 52 then b.amount
  else if k = 55 then 0xc000
  else if k = 56 ∨ k = 57 then Tokenizer.word b.scene.sig.length
  else if k = 58 then 0x9000
  else if k = 59 ∨ k = 60 then Tokenizer.word b.scene.pk.length
  else 0

/-- The first memory with the engine and the list. -/
def laid (b : Board) : Memory := fun x =>
  let o := x.toNat - 0x4000000
  if x.toNat < 0x4000000 ∨ 0x40001e8 ≤ x.toNat then b.scene.start x
  else (b.word (o / 8) >>> (8 * (o % 8))).truncate 8

/-- The memory at the entry of Execute. The first 6070 words of the arena are in
use. -/
def memory (b : Board) : Memory := arena.settle b.laid 6070

end Board

variable {b : Board} {k n o w : Nat} {a x : Word}

/-- What the address is as a number. -/
theorem spot_nat (few : k ≤ 7 * 2 ^ 49 - 2 ^ 23) : (spot k).toNat = 0x4000000 + 8 * k := by
  rw [spot, word, BitVec.toNat_ofNat]
  omega

/-- The address `k` of the arena, as an offset from the engine. -/
theorem spot_off : spot k = spot 0 + word (8 * k) := by
  rw [spot, spot, word, word, word, ← BitVec.ofNat_add, Nat.mul_zero, Nat.add_zero]

/-- The scene is still there. -/
theorem memory_same (h : given x) : b.memory x = b.scene.start x := by
  have place : (x.toNat < 0x4000000 ∨ 0x40001e8 ≤ x.toNat) ∧ ¬arena.Record x := by
    rcases h with low | high
    · exact ⟨.inl low.1.2, low.2⟩
    refine ⟨.inr (by omega), fun mine => ?_⟩
    have := records mine
    omega
  rw [Board.memory, GoBump.settle_off place.2, Board.laid]
  exact ite_eq_left place.1

/-- The words in use. -/
theorem memory_used : arena.used b.memory = 6070 := by
  rw [GoBump.used, Board.memory, (arena.settle_read _ _).1]
  decide

/-- The records of the allocator are valid. -/
theorem memory_valid : arena.Valid b.memory :=
  GoBump.valid_settle (m := b.laid) (k := 6070) (by decide) fun _ _ => rfl

/-- The rest of the arena is free. -/
theorem memory_room : arena.strict.room b.memory = 8 * (7 * 2 ^ 49 - 2 ^ 23 - 6070) := by
  rw [GoBump.strict_room memory_valid]
  change 8 * (7 * 2 ^ 49 - 2 ^ 23 - arena.used b.memory) = _
  rw [memory_used]

/-- A part of a word of the engine or of the list. -/
theorem memory_part (few : o + w ≤ 488) (one : o % 8 + w ≤ 8) :
    readLE b.memory (spot 0 + word o) w =
      (b.word (o / 8) >>> (8 * (o % 8))) &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1) := by
  refine Multisig.Scene.read_part (by omega) fun j lt => ?_
  have at_ : (spot 0 + word o + BitVec.ofNat 64 j).toNat = 0x4000000 + (o + j) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, spot_nat (by decide), word, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  rw [Board.memory, GoBump.settle_off fun mine => by have := records mine; omega]
  unfold Board.laid
  dsimp only
  rw [at_, ite_eq_right (by omega), show 0x4000000 + (o + j) - 0x4000000 = o + j by omega,
    show (o + j) / 8 = o / 8 by omega, show (o + j) % 8 = o % 8 + j by omega, Nat.mul_add,
    BitVec.shiftRight_add]

/-- A word of the engine or of the list. -/
theorem memory_word (few : k < 61) : readLE b.memory (spot 0 + word (8 * k)) 8 = b.word k := by
  rw [memory_part (by omega) (by omega), show 8 * k / 8 = k by omega,
    show 8 * k % 8 = 0 by omega]
  exact (BitVec.and_allOnes).trans (BitVec.ushiftRight_zero _)

/-- A part of an engine word whose value is known. -/
theorem memory_fixed (v : Word) (o w : Nat) (r : Word) (at_ : b.word (o / 8) = v)
    (value : v >>> (8 * (o % 8)) &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1) = r)
    (few : o + w ≤ 488) (one : o % 8 + w ≤ 8) :
    readLE b.memory (spot 0 + word o) w = r := by
  rw [memory_part few one, at_, value]

end BtcLean.Impl.ISA.RV64.Model
