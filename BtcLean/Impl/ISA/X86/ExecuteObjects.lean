import BtcLean.Impl.ISA.X86.ExecuteInvoke

/-!
  # The objects that the opcode loop writes on x86-64

  A step of the opcode loop needs two objects of the constructor: the engine
  and the array of the main stack. The other results of the constructor
  matter only for the first script.

  Checked claims:
  * A successful constructor returns both objects.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (roots)
open BtcLean.Impl.ISA.X86.NewEngine

/-- The engine and the array of the main stack are new objects. -/
structure LoopObjects (p : Permissions) (live : Word → Prop) (old vm pair main : Word) : Prop where
  /-- The engine. -/
  engine : Allocated p live old vm 440
  /-- The array of the main stack. -/
  items : Allocated p (roots live vm pair) old main (24 * 1003)

variable {p : Permissions} {live : Word → Prop} {old fs vm pair script len cap main alt : Word}
  {m : Memory} {r : Nat → Word} {s : State}

/-- The constructor returns both objects. -/
theorem LoopObjects.of (h : Success p live old fs vm pair m r script len cap main alt s) :
    LoopObjects p live old vm pair main :=
  ⟨(returnedFrame h).engine, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- The result of the constructor can stand for its objects. -/
instance : CoeOut (Success p live old fs vm pair m r script len cap main alt s)
    (LoopObjects p live old vm pair main) := ⟨LoopObjects.of⟩

/-- The array of the main stack misses every live range. -/
theorem LoopObjects.fresh (h : LoopObjects p live old vm pair main) {a : Word} {n : Nat}
    (span : RV64.Span live a n) :
    BtcLean.Impl.Btcd.RiscV.DisjointRead main (24 * 1003) a n :=
  h.items.apart (span.mono fun _ ha => Or.inl (Or.inl ha))

end BtcLean.Impl.ISA.X86.Execute
