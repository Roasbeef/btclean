import BtcLean.Impl.ISA.RV64.Chain.Go.Now
import BtcLean.Impl.ISA.RV64.Chain.Go.TokenizerAt

/-!
  # The state of btcd's loop over the opcodes of a script

  The function `countSigOpsV0` has its tokenizer in its frame. It also keeps there the count
  and the last opcode.

  Checked claims:
  * `refill`: a call that takes nothing from the heap costs nothing.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The function `countSigOpsV0` runs for a caller with the registers `u` and the memory
`start`. The tokenizer has a script of `n` bytes at `d` and stands at `off`. -/
structure CountState (G : Program) (S : Given) (u : Nat → Word) (start : Memory) (d : Word)
    (accurate : Bool) (cap n off : Nat) (m : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G S ⟨u 2, [(u 2 + 8#64, 32)], 2 * G.fee, start⟩
    (u 2 + 18446744073709551496#64) (G.deep + 104)
    [(u 2 + 18446744073709551496#64, 120), (u 2 + 8#64, 32)]
    [(u 2 + 18446744073709551496#64, 120), (u 2 + 8#64, 32)] [] (2 * G.fee) m
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551496#64, 120)
  /-- The place for the arguments. -/
  args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 32)
  /-- These ranges do not meet. -/
  away : Away (u 2 + 18446744073709551496#64, 120) [(u 2 + 8#64, 32)]
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551496#64) 8 = u 1
  /-- It is even. -/
  link : (u 1).toNat % 2 = 0
  /-- The register of the goroutine. -/
  thread : u 27 = G.thread
  /-- Whether the keys of a multisignature count by their number. -/
  precise : readLE m (u 2 + 32#64) 1 = if accurate then 1#64 else 0#64
  /-- The tokenizer. -/
  at_ : TokenizerAt m (u 2 + 18446744073709551528#64) d cap n off

/-- A call that has taken nothing from the heap leaves the whole cost. -/
theorem refill {G : Program} {S : Given} {A : Activation} {sp : Word} {depth k k' : Nat}
    {w l n : List (Word × Nat)} {m m' : Memory} (h : Now G S A sp depth w l n k' m')
    (was : G.heap.room A.mem + k ≤ G.heap.room m + A.cost)
    (kept : G.heap.room m ≤ G.heap.room m') : Now G S A sp depth w l n k m' :=
  { h with room := by omega }

end BtcLean.Impl.ISA.RV64.Chain
