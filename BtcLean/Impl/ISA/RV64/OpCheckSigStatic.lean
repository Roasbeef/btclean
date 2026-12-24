import BtcLean.Impl.ISA.RV64.OpCheckSigEnv
import BtcLean.Impl.ISA.RV64.EngineSetup

/-!
  # The bytes that btcd's RV64 engine reads and never changes
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV

/-- A readable live byte outside the frame of the wrapper. -/
structure Far (p : Permissions) (live : Word → Prop) (old x : Word) : Prop where
  /-- It can be read. -/
  read : p.readable x
  /-- It is live. -/
  live : live x
  /-- It lies outside the frame. -/
  away : 296 ≤ (x - old).toNat

end BtcLean.Impl.ISA.RV64.OpCheckSig
