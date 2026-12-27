import BtcLean.Crypto.SipHash
import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointAt
import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.NameRegs
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
# The frame of `SipHashUint256Extra`

The function loads the hash of a transaction byte by byte, stores the bytes in its frame
and loads them as words.

Checked claims:

* `read_ones`: eight bytes that a program copies one by one are a copied word.
* `hashStart_words`: the four start words in the read-only data.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.SipHash
open Wide

variable {p : Permissions}

/-- A byte keeps its value when a program cuts it off and extends it. -/
theorem byte_again (m : Memory) (a : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 8 (readLE m a 1 >>> 0)) = readLE m a 1 := by
  simp [readLE]

/-- Eight copied bytes are a copied word. -/
theorem read_ones {m heap : Memory} {a b : Word} (h0 : readLE heap a 1 = readLE m b 1)
    (h1 : readLE heap (a + 1#64) 1 = readLE m (b + 1#64) 1)
    (h2 : readLE heap (a + 2#64) 1 = readLE m (b + 2#64) 1)
    (h3 : readLE heap (a + 3#64) 1 = readLE m (b + 3#64) 1)
    (h4 : readLE heap (a + 4#64) 1 = readLE m (b + 4#64) 1)
    (h5 : readLE heap (a + 5#64) 1 = readLE m (b + 5#64) 1)
    (h6 : readLE heap (a + 6#64) 1 = readLE m (b + 6#64) 1)
    (h7 : readLE heap (a + 7#64) 1 = readLE m (b + 7#64) 1) :
    readLE heap a 8 = readLE m b 8 := by
  have one {x y : Word} (same : readLE heap x 1 = readLE m y 1) : heap x = m y := by
    have := congrArg (BitVec.setWidth 8) same
    simpa [readLE] using this
  refine read_copied fun i lt => ?_
  have all : ∀ i < 8, heap (a + BitVec.ofNat 64 i) = m (b + BitVec.ofNat 64 i) := by
    intro i lt
    interval_cases i
    · simpa using one h0
    · exact one h1
    · exact one h2
    · exact one h3
    · exact one h4
    · exact one h5
    · exact one h6
    · exact one h7
  exact all i lt

/-- The start words of SipHash in the read-only data. -/
abbrev HashStart (p : Permissions) (m : Memory) : Prop :=
  Constant p coreRV64HashStartBase coreRV64HashStart m

/-- The four words. -/
theorem HashStart.words {m : Memory} (h : HashStart p m) :
    Shown p.readable 8 (10166992#64, 32) ∧ Fixed p.writable (10166992#64, 32) ∧
      readLE m 10166992#64 8 = 0x736f6d6570736575#64 ∧
      readLE m 10167000#64 8 = 0x646f72616e646f6d#64 ∧
      readLE m 10167008#64 8 = 0x6c7967656e657261#64 ∧
      readLE m 10167016#64 8 = 0x7465646279746573#64 := by
  obtain ⟨⟨shown, fixed⟩, bytes⟩ := h
  have size : coreRV64HashStart.size = 32 := by decide
  have read (i : Nat) (le : i + 8 ≤ 32) := read_image bytes (by decide) i 8 (by omega)
  refine ⟨shown, fixed, ?_, ?_, ?_, ?_⟩
  · exact (read 0 (by decide)).trans (by decide)
  · exact (read 8 (by decide)).trans (by decide)
  · exact (read 16 (by decide)).trans (by decide)
  · exact (read 24 (by decide)).trans (by decide)

/-- What the function has saved in its frame. -/
structure HashSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m heap : Memory) : Prop where
  /-- The setting of the program. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreCoinsRV64.image heap
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The first saved register. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The second saved register. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The third saved register. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The fourth saved register. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- Only the frame has changed. -/
  changes : Changes [(r 2 - 96#64, 96)] m heap

/-- The frame with the guard. -/
structure HashGuarded (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m heap : Memory) : Prop extends HashSaved p lib cell r m heap where
  /-- The guard. -/
  sg : readLE heap (r 2 - 56#64) 8 = readLE heap cell 8

/-- The outpoint is not part of the frame. -/
structure HashSite (p : Permissions) (r : Nat → Word) (o : OutPoint) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The frame. -/
  stack : Owned p.readable p.writable 8 (r 2 - 96#64, 96)
  /-- The hash of the transaction. -/
  txid : Shown p.readable 1 (r 12, 32)
  /-- Its bytes. -/
  bytes : Spells (r 12) o.txid.bytes m
  /-- The number of the output. -/
  vout : r 13 = BitVec.signExtend 64 o.vout.toBitVec
  /-- The hash lies outside the frame. -/
  apart : Apart (r 2 - 96#64, 96) (r 12, 32)

/-- The state in four registers, or without its first word. -/
def Holds (at_ : List Nat) (s : State) (u : Nat → Word) : Prop :=
  match at_ with
  | [a, b, c, d] => u a = s.v0 ∧ u b = s.v1 ∧ u c = s.v2 ∧ u d = s.v3
  | [b, c, d] => u b = s.v1 ∧ u c = s.v2 ∧ u d = s.v3
  | _ => False

/-- Registers with given values. -/
def Known (u : Nat → Word) : List (Nat × Word) → Prop
  | [] => True
  | (a, v) :: xs => u a = v ∧ Known u xs

/-- The registers between two rounds. The state is in the registers `at_`, and `more` lists
other values. -/
structure Mixing (saved at_ : List Nat) (r : Nat → Word) (s : State) (more : List (Nat × Word))
    (u : Nat → Word) : Prop where
  /-- The registers that still have the values of the caller. -/
  kept : Keeps saved u r
  /-- The stack pointer. -/
  top : u 2 = r 2 - 96#64
  /-- The state. -/
  state : Holds at_ s u
  /-- Other values. -/
  more : Known u more

/-- The rotations of a round as shifts. -/
theorem round_turns (x : Word) : x.rotateLeft 13 = x <<< 13 ||| x >>> 51 ∧
    x.rotateLeft 16 = x <<< 16 ||| x >>> 48 ∧ x.rotateLeft 17 = x <<< 17 ||| x >>> 47 ∧
    x.rotateLeft 21 = x <<< 21 ||| x >>> 43 ∧ x.rotateLeft 32 = x <<< 32 ||| x >>> 32 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Swap two summands. -/
theorem add_swap (x y z : Word) : x + (y + z) = y + (x + z) := by
  rw [← BitVec.add_assoc, BitVec.add_comm x, BitVec.add_assoc]

/-- Swap two terms of an exclusive or. -/
theorem xor_swap (x y z : Word) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm x, BitVec.xor_assoc]

/-- The value of a register after a round. -/
macro "rv_mix" : tactic => `(tactic|
  (rv_fact
   try simp only [State.round, State.before, State.behind, State.close, round_turns,
     BitVec.add_assoc, BitVec.xor_assoc, BitVec.add_comm, add_swap, BitVec.or_comm,
     BitVec.xor_comm, xor_swap]))

end BtcLean.Impl.ISA.RV64.Chain
