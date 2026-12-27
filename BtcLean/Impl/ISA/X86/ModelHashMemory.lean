import BtcLean.Impl.ISA.X86.ModelGround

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
    (index left right : Nat) : Memory :=
  grounded (engineWord mark base flags index left right) base

/-- The memory at the entry of Execute. The caller's return address is on the
stack. -/
def board (mark : Bool) (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8)
    (flags : Script.Flags) : Memory :=
  ground (engineWord mark (start body i input sig pk) flags i sig.length pk.length)
    (start body i input sig pk)

variable {body : TxBody} {i k o w : Nat} {input : TxIn} {sig pk : List UInt8}
  {flags : Script.Flags} {x : Word} {mark : Bool}

/-- The memory outside the stack. -/
theorem board_low (low : x.toNat < 0x7a0000000000) (free : ¬arena.Record x) :
    board mark body i input sig pk flags x =
      engined mark (start body i input sig pk) flags i sig.length pk.length x := ground_low low free

/-- The first memory of the example is still there. -/
theorem board_same (h : Lasting live old x) :
    board mark body i input sig pk flags x = start body i input sig pk x := ground_same h

/-- The return address lies at the stack pointer. -/
theorem board_back : readLE (board mark body i input sig pk flags) (old + 200) 8 = 0x400000 :=
  ground_back

/-- The words in use. -/
theorem board_used : arena.used (board mark body i input sig pk flags) = 6070 := ground_used

/-- The caches of the type assertions are valid. -/
theorem board_cached :
    writerAssert.Cached permissions arena.heap (board mark body i input sig pk flags) :=
  ground_cached

/-- A part of a word of the engine or of the list. -/
theorem board_part (few : o + w ≤ 488) (one : o % 8 + w ≤ 8) :
    readLE (board mark body i input sig pk flags) (spot 0 + word o) w =
      (engineWord mark (start body i input sig pk) flags i sig.length pk.length (o / 8) >>>
        (8 * (o % 8))) &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1) := ground_part few one

/-- A word of the engine or of the list. -/
theorem board_word (few : k < 61) :
    readLE (board mark body i input sig pk flags) (spot 0 + word (8 * k)) 8 =
      engineWord mark (start body i input sig pk) flags i sig.length pk.length k :=
  ground_word few

/-- The address `k` of the list, as an offset from the engine. -/
theorem spot_off : spot k = spot 0 + word (8 * k) := by
  rw [spot, spot, word, word, word, ← BitVec.ofNat_add, Nat.mul_zero, Nat.add_zero]

end BtcLean.Impl.ISA.X86.Model
