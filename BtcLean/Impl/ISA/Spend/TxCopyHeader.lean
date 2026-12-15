import BtcLean.Impl.ISA.Spend.TxView

/-!
  # Comparing the headers of the same transaction

  Checked claims:
  * Two body views of the same transaction have equal header
    words even at different addresses in different memories.
-/

namespace BtcLean.Impl.ISA.Spend.TxFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m heap : Memory} {body : TxBody} {i : Nat}

/-- Two concrete views of the same transaction agree on all eight
words, including both lengths and capacities. -/
theorem BodyAt.sameHeader {base other : Word}
    (left : BodyAt m base i body) (right : BodyAt heap other i body)
    (k : Nat) (hk : k < 8) :
    readLE m (base + word (8 * k)) 8 = readLE heap (other + word (8 * k)) 8 := by
  obtain ⟨i0, i1, i2⟩ := left.ins
  obtain ⟨j0, j1, j2⟩ := right.ins
  obtain ⟨o0, o1, o2⟩ := left.outs
  obtain ⟨p0, p1, p2⟩ := right.outs
  simp only [BitVec.add_assoc] at i1 i2 j1 j2 o1 o2 p1 p2
  interval_cases k
  · simpa [word] using left.version.trans right.version.symm
  exacts [i0.trans j0.symm, i1.trans j1.symm, i2.trans j2.symm, o0.trans p0.symm,
    o1.trans p1.symm, o2.trans p2.symm, left.lockTime.trans right.lockTime.symm]

end BtcLean.Impl.ISA.Spend.TxFixture
