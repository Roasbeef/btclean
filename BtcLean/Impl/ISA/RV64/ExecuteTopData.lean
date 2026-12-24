import BtcLean.Impl.ISA.RV64.ExecuteTopItem

/-!
  # The engine state around the final stack check on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

/-- The state of the engine when the locking script has ended, with the given
item on top of `d` other items. -/
structure TopData (p : Permissions) (live protect : Word → Prop) (m : Memory)
    (old vm main ra index : Word) (d : Nat) (buf cap : Word) (item : List UInt8)
    (heap : Memory) : Prop where
  /-- The saved links and the receiver are intact. -/
  calls : SavedCalls heap (base old) vm ra
  /-- The engine has no marked or witness program. -/
  plain : Plain heap vm index
  /-- The final check does not require exactly one item. -/
  clean : readLE heap (vm + 0) 4 &&& 32 = 0
  /-- The depth of the main stack. -/
  header : SliceAt heap (vm + 288) main (word (d + 1)) 1003
  /-- The top item. -/
  top : TopItem p protect old vm main d buf cap item heap
  /-- All protected inputs and images keep their original bytes. -/
  kept : Preserved live old 296 m heap

end BtcLean.Impl.ISA.RV64.Execute
