import BtcLean.Impl.ISA.BlockRules.CoinTable
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexAt
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall
import BtcLean.Impl.ISA.RV64.Chain.Go.SpendKey
import BtcLean.Impl.ISA.Symbolic.Regions

/-!
  # The array of the outpoints that btcd needs on RV64

  Checked claims:
  * `outpoint_part`: an outpoint is a part of the array.
  * `NeedAt.same`: the outpoints stay while their memory does.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide Go BlockRules

/-- The array at `d` has these outpoints. It has room for `room` outpoints. -/
structure NeedAt (G : Program) (A : Activation) (d : Word) (room : Nat) (l : List OutPoint)
    (m : Memory) : Prop where
  /-- The array can be written. -/
  cells : Owned G.p.readable G.p.writable 4 (d, 36 * room)
  /-- The outpoints. -/
  keys : ∀ (i : Nat) (lt : i < l.length), keyAt m (d + BitVec.ofNat 64 (36 * i)) 36 = spendKey l[i]
  /-- There is enough room. -/
  fits : l.length ≤ room
  /-- The size is far below the size of the memory. -/
  small : room < 2 ^ 32
  /-- The array is new. -/
  made : Fresh G A.mem m [] (d, 36 * room)

variable {G : Program} {A : Activation} {x d : Word} {room i : Nat} {l : List OutPoint} {m : Memory}

/-- The place of one outpoint. -/
theorem outpoint_part {i room : Nat} (d : Word) (lt : i < room) (small : room < 2 ^ 32) :
    Part (d + BitVec.ofNat 64 (36 * i), 36) (d, 36 * room) :=
  part_of .add .base (by
    simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, BitVec.toNat_ofNat]
    omega)

/-- The outpoints stay while their memory does. -/
theorem NeedAt.same {heap : Memory} {sp : Word} (h : NeedAt G A d room l m)
    (same : Same (d, 36 * room) m heap) (held : Held G sp heap (d, 36 * room)) :
    NeedAt G A d room l heap :=
  { h with
    keys := fun i lt => (key_same fun x hit => same x
      (outpoint_part d (lt.trans_le h.fits) h.small x hit)).trans (h.keys i lt)
    made := h.made.last held }

end BtcLean.Impl.ISA.RV64.Chain
