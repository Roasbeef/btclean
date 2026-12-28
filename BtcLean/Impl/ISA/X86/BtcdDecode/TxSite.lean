import BtcLean.Impl.ISA.RV64.Decode.OwnMove
import BtcLean.Impl.ISA.X86.BtcdDecode.ReaderLibrary
import BtcLean.Impl.ISA.X86.BtcdDecode.TxFrame

/-!
  # A run of the transaction reader of btcd on x86-64

  The parts of the function share the arguments, the library and the ranges that
  the function writes.

  Checked claims: `TxSite` states what stays the same in all parts.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.RV64.Decode (Inside)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.X86.Go Wide

/-- The function starts with the registers `r` and the memory `start`. It may
write `ws`, and its caller gave the ranges `old` to it. -/
structure TxSite (G : Program) (S : Given) (pool r : Nat → Word) (start : Memory)
    (ws old : List (Word × Nat)) : Prop where
  /-- The functions and the constants of the binary. -/
  lib : ReaderLibrary G S pool
  /-- The arguments. -/
  args : TxArgs G r
  /-- The function can run. -/
  ready : Ready G S r start (txRanges r) [] (txDepth G + 496) 0
  /-- The function writes its frame, its arguments and the ranges of the caller. -/
  writes : Inside ws ((txFrame r :: txRanges r) ++ old)
  /-- It does not write its return address. -/
  clear : ∀ x, Hits (r 4, 8) x → Outside ws x

end BtcLean.Impl.ISA.X86.BtcdDecode
