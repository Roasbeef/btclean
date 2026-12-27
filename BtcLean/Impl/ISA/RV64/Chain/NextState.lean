import BtcLean.Impl.ISA.RV64.Chain.Go.Now
import BtcLean.Impl.ISA.RV64.Chain.Go.TokenizerAt

/-!
  # The state of the function Next of btcd's script tokenizer
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The function Next runs for a caller with the registers `u` and the memory `start`. The
tokenizer at X10 has a script of `n` bytes at `d` and stands at `off`. -/
structure NextState (G : Program) (S : Given) (u : Nat → Word) (start : Memory) (d : Word)
    (cap n off : Nat) (m : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G S ⟨u 2, [(u 2 + 8#64, 8), (u 10, 88)], 2 * G.fee, start⟩
    (u 2 + 18446744073709551512#64) G.deep
    [(u 2 + 18446744073709551512#64, 104), (u 2 + 8#64, 8), (u 10, 88)]
    [(u 2 + 18446744073709551512#64, 104), (u 2 + 8#64, 8), (u 10, 88)] [] (2 * G.fee) m
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551512#64, 104)
  /-- The place for the argument. -/
  spill : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 8)
  /-- The tokenizer. -/
  cells : Owned G.p.readable G.p.writable 8 (u 10, 88)
  /-- These ranges do not meet. -/
  away : Away (u 2 + 18446744073709551512#64, 104) [(u 2 + 8#64, 8), (u 10, 88)]
  /-- Neither do these two. -/
  far : Apart (u 2 + 8#64, 8) (u 10, 88)
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551512#64) 8 = u 1
  /-- It is even. -/
  link : (u 1).toNat % 2 = 0
  /-- The register of the goroutine. -/
  thread : u 27 = G.thread
  /-- The tokenizer has not moved yet. -/
  at_ : TokenizerAt m (u 10) d cap n off

end BtcLean.Impl.ISA.RV64.Chain
