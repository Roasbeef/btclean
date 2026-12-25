import BtcLean.Impl.ISA.RV64.ExecuteInvoke

/-!
  # The objects that the opcode loop writes on RV64

  A step of the opcode loop needs two objects of the constructor: the engine
  and the array of the main stack. The other results of the constructor
  matter only for the first script.

  Checked claims:
  * A successful constructor returns both objects.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.NewEngine

/-- The engine and the array of the main stack are new objects. -/
structure LoopObjects (p : Permissions) (live : Word → Prop) (old vm pair main : Word) : Prop where
  /-- The engine. -/
  engine : Allocated p live old vm 440
  /-- The array of the main stack. -/
  items : Allocated p (roots live vm pair) old main (24 * 1003)

variable {p : Permissions} {live : Word → Prop} {old vm pair script len cap main alt : Word}
  {m : Memory} {r : Nat → Word} {s : State}

/-- The constructor returns both objects. -/
theorem LoopObjects.of (h : Success p live old vm pair m r script len cap main alt s) :
    LoopObjects p live old vm pair main :=
  ⟨(returnedFrame h).engine, h.2.2.2.2.2.2.2.1⟩

/-- The result of the constructor can stand for its objects. -/
instance : CoeOut (Success p live old vm pair m r script len cap main alt s)
    (LoopObjects p live old vm pair main) := ⟨LoopObjects.of⟩

end BtcLean.Impl.ISA.RV64.Execute
