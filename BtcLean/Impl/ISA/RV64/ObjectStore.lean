import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.ObjectFields
import BtcLean.Impl.ISA.RV64.Block

/-!
  # A store to an object that a Go routine owns on RV64

  Checked claims:
  * An aligned store to the object is allowed, and it leaves the code of the
    routine alone.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {o w x : Word} {n : Nat}
  {I : Word → Prop} {first m heap : Memory} {l : Fields} {post : State → Prop}

/-- A write to an owned object spares a range of inputs. -/
theorem _root_.BtcLean.Impl.ISA.GoOwned.spare (own : GoOwned p H a I o n heap) {b : Word} {k : Nat}
    (span : Span I b k) : Clear [(o, n)] b k :=
  .single fun i hi => own.apart _ (span.2 i hi)

/-- The routine stores a field of its object and continues with its code. -/
theorem _root_.BtcLean.Impl.ISA.Filled.put {pc base : Word} {r : Nat → Word}
    {code : Array (BitVec 8)} (h : Filled o n first l m) (own : GoOwned p H a I o n heap)
    (align : o.toNat % 8 = 0) (span : Span I base code.size) (text : Mapped base code m)
    (off k : Nat) (even : k ∣ 8 ∧ off % k = 0) (avoid : Avoid l [(off, k)] n) (inner : off + k ≤ n)
    (value : ∀ q, readLE (storeLE k q (o + word off) w) (o + word off) k = x)
    (run : ∀ q, Filled o n first ((off, k, x) :: l) q → Mapped base code q →
      CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable (o + word off) k ∧
      CheckedArrives p ⟨pc, r, storeLE k m (o + word off) w⟩ post := by
  have next := h.store (w := w) own.write.1 off k avoid inner (value m)
  refine ⟨⟨?_, own.write.field off k inner⟩, run _ next ?_⟩
  · have small := own.write.1
    have bound := o.isLt
    have pos := Nat.pos_of_dvd_of_pos even.1 (by decide)
    have less : off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt less,
      Nat.mod_mod_of_dvd _ (even.1.trans (by decide)), Nat.add_mod, even.2,
      Nat.mod_eq_zero_of_dvd (even.1.trans (Nat.dvd_of_mod_eq_zero align))]
    simp
  have step : Changes [(o, n)] m (storeLE k m (o + word off) w) :=
    .store (List.mem_singleton_self _) inner rfl _ _
  exact step.mapped (own.spare span) text

/-- The same rule for the first field. -/
theorem _root_.BtcLean.Impl.ISA.Filled.putBase {pc base : Word} {r : Nat → Word}
    {code : Array (BitVec 8)} (h : Filled o n first l m) (own : GoOwned p H a I o n heap)
    (align : o.toNat % 8 = 0) (span : Span I base code.size) (text : Mapped base code m)
    (k : Nat) (even : k ∣ 8 ∧ 0 % k = 0) (avoid : Avoid l [(0, k)] n) (inner : 0 + k ≤ n)
    (value : ∀ q, readLE (storeLE k q o w) o k = x)
    (run : ∀ q, Filled o n first ((0, k, x) :: l) q → Mapped base code q →
      CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable o k ∧ CheckedArrives p ⟨pc, r, storeLE k m o w⟩ post := by
  have zero : o + word 0 = o := BitVec.add_zero _
  have done := h.put (w := w) (x := x) (pc := pc) (r := r) own align span text 0 k even avoid inner
    (by rw [zero]; exact value) run
  rwa [zero] at done

end BtcLean.Impl.ISA.RV64
