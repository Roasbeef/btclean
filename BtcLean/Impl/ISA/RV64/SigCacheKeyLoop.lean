import BtcLean.Impl.ISA.RV64.SigCacheLoop

/-!
  # The byte loop of the eviction from btcd's signature cache on RV64

  The method Add copies an old key of 32 bytes to its frame before it deletes
  that key. The loop uses registers that no other linked function uses for it.

  Checked claims:
  * This loop copies a word in each round, like the other copy loops.
-/

namespace BtcLean.Impl.ISA.RV64.ByteLoop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.RV64.Execute (transferByte)

set_option maxRecDepth 32768

/-- The loop with its source in register 7 and its destination in register 12. -/
def fromKey : Array (BitVec 8) := #[
    0x83#8, 0x82#8, 0x03#8, 0x00#8, 0x23#8, 0x00#8, 0x56#8, 0x00#8, 0x83#8, 0x82#8, 0x13#8,
    0x00#8, 0xa3#8, 0x00#8, 0x56#8, 0x00#8, 0x83#8, 0x82#8, 0x23#8, 0x00#8, 0x23#8, 0x01#8,
    0x56#8, 0x00#8, 0x83#8, 0x82#8, 0x33#8, 0x00#8, 0xa3#8, 0x01#8, 0x56#8, 0x00#8, 0x83#8,
    0x82#8, 0x43#8, 0x00#8, 0x23#8, 0x02#8, 0x56#8, 0x00#8, 0x83#8, 0x82#8, 0x53#8, 0x00#8,
    0xa3#8, 0x02#8, 0x56#8, 0x00#8, 0x83#8, 0x82#8, 0x63#8, 0x00#8, 0x23#8, 0x03#8, 0x56#8,
    0x00#8, 0x83#8, 0x82#8, 0x73#8, 0x00#8, 0xa3#8, 0x03#8, 0x56#8, 0x00#8, 0xa1#8, 0x03#8,
    0x21#8, 0x06#8, 0xe3#8, 0x1e#8, 0x73#8, 0xfa#8]

variable {p : Permissions} {b : Word}

/-- A round from register 7 to register 12. -/
theorem roundKey (ex : TextAccess p b fromKey.size) : Round p b fromKey 7 12 := by
  intro r m text apart read write
  have safe := codeAway write ex.2
  have initial : Prefix m m (r 7) (r 12) 8 0 := Core.Copy.start
  have start : b = b + BitVec.ofNat 64 0 := (BitVec.add_zero b).symm
  rw [show (⟨b, r, m⟩ : State) = ⟨b + BitVec.ofNat 64 0, r, m⟩ by rw [← start]]
  rv_window text ex
  rw [← BitVec.add_zero (r 7), ← BitVec.add_zero (r 12)]
  apply transferByte text safe read write apart initial (by decide) (by decide)
  intro mem image copied
  simp only [BitVec.add_zero]
  iterate 7
    rv_window image ex
    apply transferByte text safe read write apart copied (by decide) (by decide)
    intro mem image copied
  rv_window image ex
  refine ⟨_, .refl, ?_, rfl, rfl, fun k a b c => by simp [put_apply, a, b, c], copied.store⟩
  simp [eq_comm (a := r 6)]

end BtcLean.Impl.ISA.RV64.ByteLoop
