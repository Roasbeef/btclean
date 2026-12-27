import BtcLean.Impl.ISA.RV64.Reflect.CodeLoaded
import BtcLean.Impl.ISA.RV64.Tape.Plan
import BtcLean.Impl.ISA.RV64.Tape.Serves
import BtcLean.Impl.ISA.Reflect.Storage
import BtcLean.Impl.ISA.Tape.Content

/-!
  # The conditions for a symbolic run on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Tape

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Reflect (Layout)
open BtcLean.Impl.ISA.Tape

/-- The memory ranges have their places, the code is in memory, and the functions that it calls
follow their contracts. -/
structure Plan.Fits (G : Plan) (W : World) (p : Permissions) (lib : Library)
    (code : Memory → Prop) : Prop where
  /-- The memory ranges have their places and permissions. -/
  layout : Layout W.place p G.shapes
  /-- The machine code is in memory. -/
  loaded : ∀ m, code m → G.code.Loaded p m
  /-- All code stays there. -/
  kept : ∀ m heap, code m → Wide.Frozen p m heap → code heap
  /-- No object has the address zero. -/
  null : ¬p.readable 0
  /-- The return address is even. -/
  even : (W.base 1).toNat % 2 = 0
  /-- The contracts of the called functions. -/
  serves : ∀ c ∈ G.callees, Serves p lib code c (W.calls c.number)

end BtcLean.Impl.ISA.RV64.Tape
