import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # The order of block index entries in memory

  Core activates the last one of its candidates. The definitions read the work,
  the sequence number and the address of an entry. The offsets are the same on
  RV64 and x86-64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

variable {m : Memory} {a b : Word}

/-- The sequence number of the entry at `a`. -/
def sequence (m : Memory) (a : Word) : Int := ((readLE m (a + 140#64) 4).setWidth 32).toInt

/-- The entry at `a` comes before the entry at `b`: it has less work, or the
same work and a later arrival, or the higher address if all else agrees. -/
def Before (m : Memory) (a b : Word) : Prop :=
  number m (a + 40#64) 32 < number m (b + 40#64) 32 ∨
    number m (a + 40#64) 32 = number m (b + 40#64) 32 ∧
      (sequence m b < sequence m a ∨ sequence m a = sequence m b ∧ b.toNat < a.toNat)

/-- The order can be decided. -/
instance instDecidableBefore : Decidable (Before m a b) := by unfold Before; infer_instance

end BtcLean.Impl.ISA.RV64.Chain
