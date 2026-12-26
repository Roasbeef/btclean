import BtcLean.Impl.ISA.GoEffect

/-!
  # Later steps on newer objects

  A Go object may move to a new allocation while a routine works with it. The
  caller of the routine then sees changes only in the old ranges.

  Checked claims:
  * Later steps may write ranges that were free at the start. The combined
    effect does not list them.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Two effects in a row. Every range of the second one lies in a range of the
first one, or it was free at the start. -/
theorem GoEffect.renew {p : Permissions} {C : GoAssert} {H : GoHeap} {sp : Word}
    {rs qs : List (Word × Nat)} {cost more : Nat} {first m heap : Memory}
    (h : GoEffect p C H sp rs cost first m) (e : GoEffect p C H sp qs more m heap)
    (cover : ∀ q ∈ qs, (∃ r ∈ rs, Inside q r) ∨ ∀ i, i < q.2 → ¬H.live first (q.1 + word i)) :
    GoEffect p C H sp rs (cost + more) first heap where
  grown := h.grown.trans e.grown
  kept x safe off := by
    refine (e.kept x (safe.grown h.grown) fun q mem => ?_).trans (h.kept x safe off)
    rcases cover q mem with ⟨r, one, inner⟩ | free
    · exact inner.outside (off r one)
    by_contra! inside
    have bad := free _ inside
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      at bad
    exact bad safe.live
  tables tab t := e.tables tab (h.tables tab t)
  cached c := e.cached (h.cached c)

end BtcLean.Impl.ISA
