import BtcLean.Impl.ISA.RV64.Chain.HeldVector
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Saved

/-!
# The place for the last push in Core's redeem script count

After its loop, `CScript::GetSigOpCount(const CScript&)` builds a script from
the data of the last push. This module states the condition in front of the
copy of the bytes: the place for them exists and is apart from everything else.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The place `d` for the bytes `data` of the vector at `b`. The function has
the registers `u`. -/
structure RedeemPlace (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) (spent : Nat) (data : List UInt8) (b : Word) (c : Nat)
    (d : Word) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 160#64
  /-- The number of bytes. -/
  u8 : u 8 = BitVec.ofNat 64 data.length
  /-- The bytes of the vector. -/
  u9 : u 9 = b
  /-- The new script object. -/
  u10 : u 10 = r 2 - 120#64
  /-- The value of the size field. -/
  u18 : u 18 = BitVec.ofNat 64 (if data.length ≤ 28 then data.length else data.length + 29)
  /-- The end of the bytes of the vector. -/
  u19 : u 19 = b + BitVec.ofNat 64 data.length
  /-- The address of the guard. -/
  u22 : u 22 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 24, 25, 26, 27] u r
  /-- The frame. -/
  saved : RedeemSaved p lib cell r heap
  /-- The vector. -/
  held : HeldVector p H (r 2 - 4368#64, 4368) (r 2 - 144#64) m spent data b c heap
  /-- The program may use the place. -/
  own : Owned p.readable p.writable 1 (d, data.length)
  /-- It does not wrap around the address space. -/
  wrap : d.toNat + data.length < 2 ^ 64
  /-- The place is in the object, or it is a new block. -/
  place : (data.length ≤ 28 ∧ d = r 2 - 120#64) ∨ 28 < data.length ∧
    d ≠ 0#64 ∧ readLE heap (r 2 - 120#64) 8 = d ∧ H.block heap d data.length ∧
      Unused H m (d, data.length) ∧ Apart (d, data.length) (b, c)

end BtcLean.Impl.ISA.RV64.Chain
