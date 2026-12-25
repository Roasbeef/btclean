import BtcLean.Impl.ISA.RV64.HasherPoint

/-!
  # A service call from a hashing routine

  The state at a service entry has the return address in RA and the
  receiver or destination in A0.
-/

namespace BtcLean.Impl.ISA.RV64.Hasher

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service library saved)

set_option maxRecDepth 65536

/-- The state at a service entry with memory `tmp`. -/
structure Call (R : Routine) (k : Service) (sp : Word) (g : Nat → Word) (tmp : Memory)
    (obj back : Word) (u : State) : Prop where
  /-- The linked entry of the service. -/
  pc : u.pc = k.base
  /-- The routine's last stores are done. -/
  mem : u.mem = tmp
  /-- The stack pointer is at the bottom of the frame. -/
  top : u.regs 2 = sp
  /-- RA is the return address. -/
  link : u.regs 1 = R.base + back
  /-- A0 is the receiver or the destination. -/
  obj : u.regs 10 = obj
  /-- The live pointers in callee-saved registers. -/
  kept : ∀ j ∈ saved, u.regs j = g j

end BtcLean.Impl.ISA.RV64.Hasher
