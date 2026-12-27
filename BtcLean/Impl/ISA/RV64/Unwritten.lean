import BtcLean.Impl.ISA.RV64.Blind

/-!
  # Changes that stay in writable memory

  Checked claims:
  * Changes of writable ranges only reach bytes that the permissions let the
    code write.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory)

variable {q : Permissions} {permit : Word → Prop} {a x : Word} {n : Nat} {m heap : Memory}
  {rs : List (Word × Nat)}

/-- Every byte of an accessible range is accessible. -/
theorem Span.hit (h : Span permit a n) (lt : (x - a).toNat < n) : permit x := by
  have := h.2 _ lt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- Changes of writable ranges. -/
theorem Permissions.Unwritten.of_changes (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Span q.writable r.1 r.2) : q.Unwritten m heap := fun x no =>
  keep x fun r mem => not_lt.mp fun lt => no ((own r mem).hit lt)

end BtcLean.Impl.ISA.RV64
