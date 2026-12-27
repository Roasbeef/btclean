import BtcLean.Impl.ISA.X86.Chain.TokenWalk

/-!
  # One call of the reader in a walk over a script on x86-64

  Checked claims:
  * `WalkStep` states what the caller knows after the call: the walk is at the
    next token.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HeldVector TokenWalk)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Script
open Wide

/-- The reader was called with the registers `w`, and it returned with `q` and
`out`. The walk was at the bytes `rest`. -/
structure WalkStep (p : Permissions) (H : Heap (UserData p)) (S : Word × Nat) (cur vec stop : Word)
    (sig : List UInt8) (m : Memory) (rest : List UInt8) (w q : Nat → Word)
    (out : Memory) : Prop where
  /-- The local vector. -/
  held : ∃ spent next d e, spent ≤ sig.length ∧
    HeldVector (user p) H S vec m spent next d e out
  /-- The next token. -/
  next : (q 0 = 0#64 ∧ pushOnlyLastData sig [] = none) ∨ ∃ tk tail,
    tail.length < rest.length ∧ q 0 = 1#64 ∧ readLE out (w 2) 4 = BitVec.ofNat 64 tk ∧ tk < 256 ∧
      if tk ≤ 0x60 then
        ∃ next ptr d e, TokenWalk (user p) H S cur vec stop sig m tail next ptr d e out
      else pushOnlyLastData sig [] = none

end BtcLean.Impl.ISA.X86.Chain
