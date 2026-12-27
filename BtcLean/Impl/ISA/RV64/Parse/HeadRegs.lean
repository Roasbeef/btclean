import BtcLean.Impl.ISA.RV64.Parse.HeadMid

/-!
  # The registers of Core's block reader on RV64

  Checked claims: none. This module has definitions only.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

/-- The registers between two parts of the header. The stream is at `a` and the
guard at `cell`. -/
structure HeadRegs (r : Nat → Word) (cell a : Word) (u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 144#64
  /-- The stream. -/
  u8 : u 8 = a
  /-- The block. -/
  u9 : u 9 = r 11
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- The vector of transactions. -/
  u19 : u 19 = r 11 + 80#64
  /-- The other registers. -/
  kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r

/-- The function has reached the code at the offset `off` with `k` bytes of the
header, or the stream was too short for them and the function has thrown. -/
def HeadStep (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (bs : List UInt8) (k : Nat)
    (off : Word) (t : State) : Prop :=
  (HeadMid p lib H cell kind v r m a b size bs k t.mem ∧ t.pc = coreRV64ReadBlockBase + off ∧
    HeadRegs r cell a t.regs) ∨ (bs.length < 80 ∧ Thrown t)

end BtcLean.Impl.ISA.RV64.Parse
