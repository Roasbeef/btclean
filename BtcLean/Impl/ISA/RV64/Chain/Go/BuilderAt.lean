import BtcLean.Impl.ISA.RV64.Chain.Go.Program

/-!
  # A script builder of btcd in memory

  The structure txscript.ScriptBuilder has a slice with the script and an error.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The builder at `b` has a script of `len` bytes at `d` and no error. The array has room
for `cap` bytes. -/
structure BuilderAt (m : Memory) (b d : Word) (len cap : Nat) : Prop where
  /-- The pointer to the script. -/
  data : readLE m b 8 = d
  /-- Its length. -/
  len : readLE m (b + 8#64) 8 = BitVec.ofNat 64 len
  /-- The size of its array. -/
  cap : readLE m (b + 16#64) 8 = BitVec.ofNat 64 cap
  /-- There is no error. -/
  fine : readLE m (b + 24#64) 8 = 0#64

end BtcLean.Impl.ISA.RV64.Go
