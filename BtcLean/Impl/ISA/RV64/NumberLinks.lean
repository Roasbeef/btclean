import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.RV64.NumberNip
import BtcLean.Impl.ISA.RV64.NumberOpcode

/-!
  # The linked code behind the numeric opcodes on RV64

  A numeric opcode calls PopInt and PushInt. These call the removal of a stack
  item, the number parser, the conversion of errors and the allocator.

  Checked claims:
  * The linked code of these routines gives everything that the proofs of the
    numeric opcodes need, also for an empty stack.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop (Given Job Visit)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The routines that a numeric opcode reaches are linked, and the library
serves their runtime calls. -/
structure NumberLinks (G : Ground) (lib : Library) : Prop where
  /-- PopInt. -/
  pop : Linked G.p G.I G.start (btcdRV64StackPopIntBase, btcdRV64StackPopInt)
  /-- The removal of an item. -/
  nip : Linked G.p G.I G.start (btcdRV64NipNBase, btcdRV64NipN)
  /-- The number parser. -/
  number : Linked G.p G.I G.start (btcdRV64MakeScriptNumBase, btcdRV64MakeScriptNum)
  /-- The conversion of errors. -/
  box : BoxCode G lib
  /-- The push. -/
  push : PushCode G lib

/-- The engine is writable in the loop, so the links are enough. -/
theorem NumberLinks.needs {j : Job} {v : Visit} {m : Btcd.RiscV.Memory} {lib : Library}
    (h : NumberLinks (ground j v m) lib) (given : Given j v m) :
    NumberNeeds (ground j v m) lib :=
  ⟨⟨h.pop, h.nip, h.number, h.box, nip_fails h.nip h.box given.holds.engine.write⟩, h.push⟩

end BtcLean.Impl.ISA.RV64
