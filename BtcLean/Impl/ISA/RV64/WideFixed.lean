import BtcLean.Impl.ISA.Core.ShaPieces
import BtcLean.Impl.ISA.RV64.WideMachine
import BtcLean.Impl.ISA.Symbolic.Regions

/-!
  # Data that a program never writes

  Checked claims:

  * a range that is never written has the same contents after a run
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.Symbolic

variable {p : Permissions} {m heap : Memory} {a : Word} {n : Nat}

/-- A byte of a range that is never written keeps its value. -/
theorem Frozen.byte (keep : Frozen p m heap) (fixed : Fixed p.writable (a, n)) {i : Nat}
    (lt : i < n) : heap (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i) :=
  keep _ (fixed _ (hits_offset lt))

/-- A read of a range that is never written keeps its value. -/
theorem Frozen.read (keep : Frozen p m heap) (fixed : Fixed p.writable (a, n)) :
    readLE heap a n = readLE m a n := by
  have same (i : Nat) (lt : i < n) := keep.byte fixed lt
  clear fixed
  induction n with
  | zero => rfl
  | succ n ih => rw [readLE, readLE, ih fun i lt => same i (by omega), same n (by omega)]

/-- The bytes of a range that is never written keep their values. -/
theorem Frozen.slice (keep : Frozen p m heap) (fixed : Fixed p.writable (a, n)) :
    slice heap a n = slice m a n := Core.Sha.slice_congr fun _ lt => keep.byte fixed lt

/-- A part of a range that is never written keeps its value. -/
theorem Frozen.part (keep : Frozen p m heap) (fixed : Fixed p.writable (a, n)) {off k : Nat}
    (fits : off + k ≤ n) :
    readLE heap (a + BitVec.ofNat 64 off) k = readLE m (a + BitVec.ofNat 64 off) k :=
  keep.read (fixed.part (Part.at_ (s := (a, n)) _ _ (by
    have := Nat.mod_le off (2 ^ 64)
    rw [BitVec.toNat_ofNat]
    dsimp only
    omega)))

end BtcLean.Impl.ISA.RV64.Wide
