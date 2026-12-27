import BtcLean.Impl.ISA.Spend.BodyAligned

/-!
  # The capacities in a Go transaction

  A Go slice has at least as much capacity as length. Code that reslices a
  script computes with its capacity.

  Checked claims:
  * The capacities depend only on the bytes of the transaction.
-/

namespace BtcLean.Impl.ISA.Spend.TxRead

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)

/-- Every script of the transaction has a sufficient and legal capacity. -/
structure Full (m : Memory) (base : Word) : Prop where
  /-- The unlocking scripts. -/
  unlock : ∀ j < count m (base + 8), count m (entry m (base + 8) j + 40) ≤
    (readLE m (entry m (base + 8) j + 56) 8).toNat ∧
    (readLE m (entry m (base + 8) j + 56) 8).toNat < 2 ^ 63
  /-- The locking scripts. -/
  lock : ∀ j < count m (base + 32), count m (entry m (base + 32) j + 8) ≤
    (readLE m (entry m (base + 32) j + 24) 8).toNat ∧
    (readLE m (entry m (base + 32) j + 24) 8).toNat < 2 ^ 63

variable {P : Word → Prop} {m heap : Memory} {base : Word}

/-- The capacities survive every step that keeps the bytes of the transaction. -/
theorem Full.kept (h : Full m base) (same : ∀ x, P x → heap x = m x) (span : Spans P m base) :
    Full heap base := by
  have field (off : Nat) (fits : off + 8 ≤ 64) := Spans.keep same (span.header.field off 8 fits)
  have ip : readLE heap (base + 8) 8 = readLE m (base + 8) 8 := field 8 (by decide)
  have op : readLE heap (base + 32) 8 = readLE m (base + 32) 8 := field 32 (by decide)
  have ic : count heap (base + 8) = count m (base + 8) := by
    rw [count, count, BitVec.add_assoc]
    exact congrArg BitVec.toNat (field 16 (by decide))
  have oc : count heap (base + 32) = count m (base + 32) := by
    rw [count, count, BitVec.add_assoc]
    exact congrArg BitVec.toNat (field 40 (by decide))
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [ic] at hj
    have row := span.input j hj
    have at_ : entry heap (base + 8) j = entry m (base + 8) j := by
      rw [entry, entry, ip]
      exact Spans.keep same (span.ins.field (8 * j) 8 (by omega))
    rw [at_, count, BitVec.add_assoc,
      show readLE heap (entry m (base + 8) j + (40 + 8)) 8 = _ from
        Spans.keep same (row.field 48 8 (by decide)),
      show readLE heap (entry m (base + 8) j + 56) 8 = _ from
        Spans.keep same (row.field 56 8 (by decide))]
    have full := h.unlock j hj
    rwa [count, BitVec.add_assoc] at full
  rw [oc] at hj
  have row := span.output j hj
  have at_ : entry heap (base + 32) j = entry m (base + 32) j := by
    rw [entry, entry, op]
    exact Spans.keep same (span.outs.field (8 * j) 8 (by omega))
  rw [at_, count, BitVec.add_assoc,
    show readLE heap (entry m (base + 32) j + (8 + 8)) 8 = _ from
      Spans.keep same (row.field 16 8 (by decide)),
    show readLE heap (entry m (base + 32) j + 24) 8 = _ from
      Spans.keep same (row.field 24 8 (by decide))]
  have full := h.lock j hj
  rwa [count, BitVec.add_assoc] at full

end BtcLean.Impl.ISA.Spend.TxRead
