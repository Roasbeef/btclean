import BtcLean.Impl.ISA.RV64.Memmove
import BtcLean.Impl.ISA.Core.Memcmp

/-!
  # RV64 calls to the linked memcmp stub

  The PLT transfer is checked from pinned bytes. Only the external
  library response uses a contract, including the RV64 int extension.

  Checked claims:
  * The resolved stub forwards the actual ranges and link.
  * A reply exists and its zero test is equivalent to byte equality.
-/

namespace BtcLean.Impl.ISA.RV64.Memcmp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {base fn a b ret : Word} {p : Permissions} {r : Nat → Word}
  {m : Memory} {s t : State} {n : Nat}

/-- The reached comparison reads two ranges with the same length.
Its entry, return link and stack obey the RV64 alignment rules. -/
def Request (p : Permissions) (fn : Word) (n : Nat) (s : State) : Prop :=
  s.pc = fn ∧ fn &&& ~~~1 = fn ∧ s.regs 1 &&& ~~~1 = s.regs 1 ∧
  (s.regs 2).toNat % 16 = 0 ∧ s.regs 12 = word n ∧ n < 2 ^ 64 ∧
  Span p.readable (s.regs 10) n ∧ Span p.readable (s.regs 11) n

/-- The resolved stub forwards the original link, both ranges
and the byte count, changing only its two scratch registers. -/
theorem throughStub
    (mapped : Text.Mapped base coreRV64MemcmpPLT m)
    (slot : DataAccess p.readable (base + 0xca2f58#64) 8)
    (resolved : readLE m (base + 0xca2f58#64) 8 = fn)
    (even : fn &&& ~~~1 = fn)
    (ex : TextAccess p base coreRV64MemcmpPLT.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = fn ∧ t.mem = m ∧ ∀ j, j ≠ 6 → j ≠ 28 → t.regs j = r j) := by
  rw [← BitVec.add_zero base]
  rv_block mapped
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  rw [resolved, even]
  refine ⟨slot, _, .refl, rfl, rfl, ?_⟩
  intro j a b
  simp [put_apply, a, b]

/-- The service returns a sign-extended C int computed from the
two reached ranges. The memory stays unchanged and the callee
preserves all saved registers. -/
def Reply (n : Nat) (s t : State) : Prop :=
  t.pc = s.regs 1 ∧ t.mem = s.mem ∧
  (∀ j, j ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] → t.regs j = s.regs j) ∧
  Core.Memcmp.Response s.mem (s.regs 10) (s.regs 11) n (t.regs 10) ∧
  ((t.regs 10).truncate 32).signExtend 64 = t.regs 10

/-- Every pair of ranges admits a reply satisfying the ABI. -/
theorem possible (n : Nat) (s : State) : ∃ t, Reply n s t := by
  obtain ⟨v, ok, ext⟩ := Core.Memcmp.Response.canonical s.mem (s.regs 10) (s.regs 11) n
  refine ⟨⟨s.regs 1, put s.regs 10 v, s.mem⟩, rfl, rfl, ?_, ok, ext⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

/-- RV64 can test all 64 bits because the ABI requires sign
extension from the low 32-bit comparison result. -/
theorem Reply.zero {xs ys : List UInt8}
    (h : Reply n s t) (lx : xs.length = n) (ly : ys.length = n)
    (left : ∀ i (hi : i < xs.length), s.mem (s.regs 10 + word i) = xs[i].toBitVec)
    (right : ∀ i (hi : i < ys.length), s.mem (s.regs 11 + word i) = ys[i].toBitVec) :
    t.regs 10 = 0 ↔ xs = ys := by
  rw [← h.2.2.2.1.zero lx ly left right]
  constructor
  · intro eq
    rw [eq]
    rfl
  intro eq
  exact h.2.2.2.2.symm.trans (by rw [eq]; rfl)

end BtcLean.Impl.ISA.RV64.Memcmp
