import BtcLean.Impl.ISA.MultisigScene
import BtcLean.Impl.ISA.X86.ModelObjects

/-!
  # A memory at the entry of Execute for a P2SH spend

  The memory of the P2PK example holds the code, the transaction and both
  scripts. This module adds the engine that NewEngine makes for a P2SH output:
  the list holds the unlocking script and the locking script, and both stacks are
  empty. A parameter says if the P2SH marker is set.

  Checked claims:
  * Every aligned part of a word of the engine and of the list has its value.
  * The code, the constants, the transaction and the scripts are still there.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend (flagWord)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)

/-- The word `k` of the engine and of the list of scripts behind it. The scripts
have `left` and `right` bytes. -/
def engineWord (mark : Bool) (base : Memory) (flags : Script.Flags)
    (index left right k : Nat) : Word :=
  if k = 0 then flagWord flags
  else if k ≤ 8 then readLE base (0x2000 + BitVec.ofNat 64 (8 * (k - 1))) 8
  else if k = 9 then word index
  else if k = 10 then bif mark then 0x10000 else 0
  else if k = 16 then spot 55
  else if k = 17 ∨ k = 18 then 2
  else if k = 22 ∨ k = 55 then 0xc000
  else if k = 23 ∨ k = 24 ∨ k = 56 ∨ k = 57 then word left
  else if k = 26 then 0xffffffff
  else if k = 36 then spot 61
  else if k = 38 then word 1003
  else if k = 40 then spot 3070
  else if k = 42 then word 1000
  else if k = 58 then 0x9000
  else if k = 59 ∨ k = 60 then word right
  else 0

/-- The first memory with the engine and the list. -/
def engined (mark : Bool) (base : Memory) (flags : Script.Flags)
    (index left right : Nat) : Memory := fun x =>
  let o := x.toNat - 0x4000000
  if x.toNat < 0x4000000 ∨ 0x40001e8 ≤ x.toNat then base x
  else (engineWord mark base flags index left right (o / 8) >>> (8 * (o % 8))).truncate 8

/-- The memory at the entry of Execute. The caller's return address is on the
stack. -/
def board (mark : Bool) (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8)
    (flags : Script.Flags) : Memory :=
  arena.settle (storeLE 8 (engined mark (start body i input sig pk) flags i sig.length pk.length)
    (old + 200) 0x400000) 6070

/-- The inputs of Execute: everything below the arena except for the records, and
the list of scripts. -/
def issued (x : Word) : Prop :=
  (x.toNat < 0x4000000 ∧ ¬arena.Record x) ∨ 0x40001b8 ≤ x.toNat ∧ x.toNat < 0x40001e8

variable {body : TxBody} {i k n o w : Nat} {input : TxIn} {sig pk : List UInt8}
  {flags : Script.Flags} {a x : Word} {base : Memory} {index left right : Nat} {mark : Bool}

/-- The memory outside the stack. -/
theorem board_low (low : x.toNat < 2 ^ 46) (free : ¬arena.Record x) :
    board mark body i input sig pk flags x =
      engined mark (start body i input sig pk) flags i sig.length pk.length x := by
  unfold board
  rw [GoBump.settle_off free, storeLE, ite_eq_right]
  rw [BitVec.toNat_sub, show (old + 200).toNat = 0x6000000000c8 from by decide]
  omega

/-- The first memory of the example is still there. -/
theorem board_same (h : Lasting live old x) :
    board mark body i input sig pk flags x = start body i input sig pk x := by
  obtain ⟨low, free⟩ := lasting_low h
  rw [board_low (by omega) free, engined]
  exact ite_eq_left (.inl low)

/-- The return address lies at the stack pointer. -/
theorem board_back : readLE (board mark body i input sig pk flags) (old + 200) 8 = 0x400000 := by
  refine (Spend.TxRead.Spans.keep (P := fun x => 0x600000000000 ≤ x.toNat)
    (fun x high => GoBump.settle_off fun mine => ?_)
      (interval (a := old + 200) (by decide) fun x lo _ => ?_)).trans
        (Btcd.RiscV.readLE_store64 _ _ _)
  · have := records mine
    omega
  exact Nat.le_trans (by decide) lo

/-- The words in use. -/
theorem board_used : arena.used (board mark body i input sig pk flags) = 6070 := by
  rw [GoBump.used, board, (arena.settle_read _ _).1]
  decide

/-- The caches of the type assertions are valid. -/
theorem board_cached :
    writerAssert.Cached permissions arena.heap (board mark body i input sig pk flags) :=
  (arena.settled usable.1).1

/-- The inputs of the example are inputs of Execute. -/
theorem issued_lasting (h : Lasting live old x) : issued x := .inl (lasting_low h)

/-- An input is not a record. -/
theorem issued_free (h : issued x) : ¬arena.Record x := by
  rcases h with low | high
  · exact low.2
  intro mine
  have := records mine
  omega

/-- A part of a word of the engine or of the list. -/
theorem board_part (few : o + w ≤ 488) (one : o % 8 + w ≤ 8) :
    readLE (board mark body i input sig pk flags) (spot 0 + word o) w =
      (engineWord mark (start body i input sig pk) flags i sig.length pk.length (o / 8) >>>
        (8 * (o % 8))) &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1) := by
  refine Multisig.Scene.read_part (by omega) fun j lt => ?_
  have at_ : (spot 0 + word o + BitVec.ofNat 64 j).toNat = 0x4000000 + (o + j) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, spot_nat (by decide), word, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  rw [board_low (by omega) fun mine => by have := records mine; omega]
  unfold engined
  dsimp only
  rw [at_, ite_eq_right (by omega), show 0x4000000 + (o + j) - 0x4000000 = o + j by omega,
    show (o + j) / 8 = o / 8 by omega, show (o + j) % 8 = o % 8 + j by omega, Nat.mul_add,
    BitVec.shiftRight_add]

/-- A word of the engine or of the list. -/
theorem board_word (few : k < 61) :
    readLE (board mark body i input sig pk flags) (spot 0 + word (8 * k)) 8 =
      engineWord mark (start body i input sig pk) flags i sig.length pk.length k := by
  rw [board_part (by omega) (by omega), show 8 * k / 8 = k by omega,
    show 8 * k % 8 = 0 by omega]
  exact (BitVec.and_allOnes).trans (BitVec.ushiftRight_zero _)

/-- The address `k` of the list, as an offset from the engine. -/
theorem spot_off : spot k = spot 0 + word (8 * k) := by
  rw [spot, spot, word, word, word, ← BitVec.ofNat_add, Nat.mul_zero, Nat.add_zero]

end BtcLean.Impl.ISA.X86.Model
