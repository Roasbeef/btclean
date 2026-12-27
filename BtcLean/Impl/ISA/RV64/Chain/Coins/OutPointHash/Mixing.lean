import BtcLean.Crypto.SipHash
import BtcLean.Impl.ISA.RV64.Chain.NameRegs
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.Reached

/-!
# The registers between two rounds of SipHash

The compiler keeps the state in registers and changes the registers from round to round. The
tactic `rv_mix` compares the value of a register with the specification of a round.

Checked claims:

* `round_turns`: the rotations of a round as shifts.
* `add_swap`, `xor_swap`: the order of two terms does not matter.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.SipHash
open Wide

/-- The state in four registers, or without its first word. -/
def StateIn (at_ : List Nat) (s : State) (u : Nat → Word) : Prop :=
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
  state : StateIn at_ s u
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
macro (name := rvMix) "rv_mix" : tactic => `(tactic|
  (rv_fact
   try simp only [State.round, State.before, State.behind, State.close, round_turns,
     BitVec.add_assoc, BitVec.xor_assoc, BitVec.add_comm, add_swap, BitVec.or_comm,
     BitVec.xor_comm, xor_swap]))

end BtcLean.Impl.ISA.RV64.Chain
