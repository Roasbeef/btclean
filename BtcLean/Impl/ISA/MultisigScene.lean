import BtcLean.Impl.ISA.MultisigCall
import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.RecordCursor
import BtcLean.Impl.ISA.Spend.BodyMoved
import BtcLean.Impl.ISA.Spend.SignatureParse
import BtcLean.Impl.ISA.StackPush

/-!
  # An example engine with the operands of OP_CHECKMULTISIG

  The theorems about btcd's opcodeCheckMultiSig assume many facts about the
  memory. This module builds a memory for them. From the address 0x11000000 on it
  has the engine, the slice of the current script, the main stack and the bytes
  of the operands. Everywhere else it keeps a given memory with the transaction
  and the script. Both processors use the same Go structures, so
  they share this memory.

  Checked claims:
  * Every word of the engine and of the main stack has the intended value.
  * The operands lie where their slices point.
-/

namespace BtcLean.Impl.ISA.Multisig.Scene

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Spend (flagWord)
open BtcLean.Impl.ISA.Spend.TxRead (SameHeader)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The address `o` bytes above the engine. -/
def spot (o : Nat) : Word := word (0x11000000 + o)

/-- The word `k` of the engine and of the slice behind it. The engine holds a
copy of the transaction header at `tx`. -/
def engineWord (base : Memory) (tx : Word) (c : Call) (cur : Cursor) (flags : Script.Flags)
    (index size k : Nat) : Word :=
  if k = 0 then flagWord flags
  else if k ≤ 8 then readLE base (tx + BitVec.ofNat 64 (8 * (k - 1))) 8
  else if k = 9 then word index
  else if k = 16 then cur.table
  else if k = 17 then word cur.count
  else if k = 19 then word cur.index
  else if k = 21 then word cur.sep
  else if k = 36 then c.main
  else if k = 37 then word (c.below + c.items.length)
  else if k = 38 then word 1003
  else if k = 47 then word c.ops
  else if k = 55 then cur.text
  else if k = 56 then word size
  else if k = 57 then word cur.cap
  else 0

/-- The word `f` of the item `d` on the main stack. The items below the operands
are empty. -/
def slotWord (c : Call) (d f : Nat) : Word :=
  if d < c.below then 0
  else match c.items[d - c.below]? with
    | none => 0
    | some x => if f = 0 then x.ptr else if f = 1 then word x.bytes.length else word x.cap

/-- The word `k` above the start of the engine. -/
def sceneWord (base : Memory) (tx : Word) (c : Call) (cur : Cursor) (flags : Script.Flags)
    (index size k : Nat) : Word :=
  if k < 61 then engineWord base tx c cur flags index size k
  else slotWord c ((k - 61) / 3) ((k - 61) % 3)

/-- The byte `j` of the operand `i`. -/
def itemByte (c : Call) (i j : Nat) : BitVec 8 :=
  match c.items[i]? with
  | none => 0
  | some x => ((x.bytes[j]?).map UInt8.toBitVec).getD 0

/-- The example memory. Each operand has 1 KiB of space. -/
def scene (base : Memory) (tx : Word) (c : Call) (cur : Cursor) (flags : Script.Flags)
    (index size : Nat) : Memory := fun x =>
  let o := x.toNat - 0x11000000
  if x.toNat < 0x11000000 ∨ 0x11110000 ≤ x.toNat then base x
  else if o < 0x8000 then
    (sceneWord base tx c cur flags index size (o / 8) >>> (8 * (o % 8))).truncate 8
  else itemByte c ((o - 0x8000) / 1024) ((o - 0x8000) % 1024)

/-- The engine, the stack and the operands have the addresses of the example. -/
structure Laid (c : Call) (cur : Cursor) : Prop where
  /-- The engine. -/
  vm : c.vm = spot 0
  /-- The main stack. -/
  main : c.main = spot 488
  /-- The slice of the only script. -/
  table : cur.table = spot 440 ∧ cur.count = 1 ∧ cur.index = 0
  /-- The stack holds all items. -/
  height : c.below + c.items.length ≤ 1000
  /-- The operands. -/
  items : ∀ i x, c.items[i]? = some x → x.ptr = spot (0x8000 + 1024 * i) ∧ x.cap = 1024 ∧
    x.bytes.length ≤ 520

variable {base m : Memory} {c : Call} {cur : Cursor} {flags : Script.Flags}
  {index size k i j o w : Nat} {x : Item} {a v tx : Word}

/-- An address of the example as a number. -/
theorem spot_nat (small : o < 2 ^ 32) : (spot o).toNat = 0x11000000 + o := by
  rw [spot, word, BitVec.toNat_ofNat]
  omega

/-- An offset from an address of the example. -/
theorem spot_add : spot o + BitVec.ofNat 64 k = spot (o + k) := by
  rw [spot, spot, word, word, ← BitVec.ofNat_add, Nat.add_assoc]

/-- The memory outside the example. -/
theorem scene_low {y : Word} (low : y.toNat < 0x11000000 ∨ 0x11110000 ≤ y.toNat) :
    scene base tx c cur flags index size y = base y := ite_eq_left low

/-- A read of up to eight bytes that hold the low part of a word. -/
theorem read_part (le : w ≤ 8)
    (bytes : ∀ j, j < w → m (a + BitVec.ofNat 64 j) = (v >>> (8 * j)).truncate 8) :
    readLE m a w = v &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1) := by
  have one (j : Nat) (lt : j < w) := bytes j lt
  interval_cases w <;> simp only [readLE] <;>
    (try rw [one 7 (by decide)]) <;> (try rw [one 6 (by decide)]) <;>
    (try rw [one 5 (by decide)]) <;> (try rw [one 4 (by decide)]) <;>
    (try rw [one 3 (by decide)]) <;> (try rw [one 2 (by decide)]) <;>
    (try rw [one 1 (by decide)]) <;> (try rw [one 0 (by decide)]) <;>
    clear one bytes <;> simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceSub] <;> bv_decide

/-- The low part of a word of the example. -/
theorem scene_part (few : k < 4096) (le : w ≤ 8) :
    readLE (scene base tx c cur flags index size) (spot (8 * k)) w =
      sceneWord base tx c cur flags index size k &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1) := by
  refine read_part le fun j lt => ?_
  have at_ : (spot (8 * k) + BitVec.ofNat 64 j).toNat = 0x11000000 + (8 * k + j) := by
    rw [spot_add, spot_nat (by omega)]
  unfold scene
  dsimp only
  rw [ite_eq_right (by omega), at_, ite_eq_left (by omega),
    show 0x11000000 + (8 * k + j) - 0x11000000 = 8 * k + j by omega,
    show (8 * k + j) / 8 = k by omega, show (8 * k + j) % 8 = j by omega]

/-- A word of the example. -/
theorem scene_word (few : k < 4096) :
    readLE (scene base tx c cur flags index size) (spot (8 * k)) 8 =
      sceneWord base tx c cur flags index size k := by
  rw [scene_part few le_rfl]
  exact BitVec.and_allOnes

/-- A word of the engine or of the slice behind it. -/
theorem engine_word (laid : Laid c cur) (few : k < 61) :
    readLE (scene base tx c cur flags index size) (c.vm + BitVec.ofNat 64 (8 * k)) 8 =
      engineWord base tx c cur flags index size k := by
  rw [laid.vm, spot_add, Nat.zero_add, scene_word (by omega), sceneWord, ite_eq_left few]

/-- The low part of such a word. -/
theorem engine_part (laid : Laid c cur) (few : k < 61) (le : w ≤ 8) :
    readLE (scene base tx c cur flags index size) (c.vm + BitVec.ofNat 64 (8 * k)) w =
      engineWord base tx c cur flags index size k &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1) := by
  rw [laid.vm, spot_add, Nat.zero_add, scene_part (by omega) le, sceneWord, ite_eq_left few]

/-- The engine holds the transaction header. -/
theorem header_same (laid : Laid c cur)
    (away : tx.toNat + 64 ≤ 0x11000000 ∨ 0x11110000 ≤ tx.toNat ∧ tx.toNat + 64 ≤ 2 ^ 64) :
    SameHeader (scene base tx c cur flags index size) tx (c.vm + 8) := by
  intro k
  have lt := k.isLt
  have low (j : Nat) (hj : j < 8) :
      (tx + BitVec.ofNat 64 (8 * k.val) + BitVec.ofNat 64 j : Word).toNat < 0x11000000 ∨
        0x11110000 ≤ (tx + BitVec.ofNat 64 (8 * k.val) + BitVec.ofNat 64 j : Word).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [show c.vm + 8 + BitVec.ofNat 64 (8 * k.val) = c.vm + BitVec.ofNat 64 (8 * (k.val + 1)) by
    rw [BitVec.add_assoc, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
      Nat.mul_succ, Nat.add_comm 8], engine_word laid (by omega), engineWord,
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
  simp only [readLE]
  rw [scene_low (low 0 (by decide)), scene_low (low 1 (by decide)),
    scene_low (low 2 (by decide)), scene_low (low 3 (by decide)),
    scene_low (low 4 (by decide)), scene_low (low 5 (by decide)),
    scene_low (low 6 (by decide)), scene_low (low 7 (by decide))]

/-- The slices of the operands are on the main stack. -/
theorem row_at (laid : Laid c cur) (at_ : c.items[i]? = some x) :
    SliceAt (scene base tx c cur flags index size) (StackPush.slot c.main (c.below + i)) x.ptr
      (word x.bytes.length) (word x.cap) := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have height := laid.height
  have field (f : Nat) (few : f < 3) : readLE (scene base tx c cur flags index size)
      (StackPush.slot c.main (c.below + i) + BitVec.ofNat 64 (8 * f)) 8 =
        slotWord c (c.below + i) f := by
    rw [StackPush.slot, laid.main, word, spot_add, spot_add,
      show 488 + 24 * (c.below + i) + 8 * f = 8 * (61 + 3 * (c.below + i) + f) by ring,
      scene_word (by omega), sceneWord, ite_eq_right (by omega),
      show (61 + 3 * (c.below + i) + f - 61) / 3 = c.below + i by omega,
      show (61 + 3 * (c.below + i) + f - 61) % 3 = f by omega]
  have value (f : Nat) : slotWord c (c.below + i) f =
      if f = 0 then x.ptr else if f = 1 then word x.bytes.length else word x.cap := by
    unfold slotWord
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, at_]
  exact ⟨(field 0 (by decide)).trans (value 0), (field 1 (by decide)).trans (value 1),
    (field 2 (by decide)).trans (value 2)⟩

/-- The bytes of the operands. -/
theorem item_at (laid : Laid c cur) (at_ : c.items[i]? = some x) (lt : j < x.bytes.length) :
    scene base tx c cur flags index size (x.ptr + word j) = x.bytes[j].toBitVec := by
  have few := (List.getElem?_eq_some_iff.mp at_).1
  have height := laid.height
  obtain ⟨ptr, -, short⟩ := laid.items i x at_
  have pos : (x.ptr + word j).toNat = 0x11000000 + (0x8000 + 1024 * i + j) := by
    rw [ptr, word, spot_add, spot_nat (by omega)]
  unfold scene
  dsimp only
  rw [ite_eq_right (by omega), pos, ite_eq_right (by omega),
    show (0x11000000 + (0x8000 + 1024 * i + j) - 0x11000000 - 0x8000) / 1024 = i by omega,
    show (0x11000000 + (0x8000 + 1024 * i + j) - 0x11000000 - 0x8000) % 1024 = j by omega, itemByte,
    at_]
  simp [lt]

end BtcLean.Impl.ISA.Multisig.Scene
