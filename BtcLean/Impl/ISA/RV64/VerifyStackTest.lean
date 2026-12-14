import BtcLean.Impl.ISA.RV64.VerifyStackView
import BtcLean.Impl.ISA.RV64.VerifyPairTest

/-!
  # Finding the top slot of an RV64 main stack

  The two loads preceding the truth scan address the final header
  relative to the occupied end pointer. The capacity pointer may
  lie farther ahead.

  Checked claims:
  * The last occupied header and its two data pointers are readable.
  * The linked scan tests precisely the final payload for any
    nonempty occupied prefix.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

variable {m heap : Memory} {remaining : Word → Prop} {items : Items}
  {low code : Word} {regs : Nat → Word}

/-- The last slot contains the complete final payload and starts
one header before the end of the occupied prefix. -/
theorem MainStack.last (h : MainStack p live m sp array capacity (items ++ [(ptr, bytes)])) :
    let last := stackEnd array (items ++ [(ptr, bytes)])
    array ≠ last ∧ DataAccess p.readable (last + -24) 8 ∧
      DataAccess p.readable (last + -16) 8 ∧
      readLE m (last + -24) 8 = ptr ∧ readLE m (last + -16) 8 = ptr + word bytes.length ∧
      Output.Holds m (array + word (24 * items.length)) ptr (ptr + word bytes.length) bytes := by
  have length : (items ++ [(ptr, bytes)]).length = items.length + 1 := by simp
  have fits := h.fits
  rw [length] at fits
  have room := h.slots.2.2.2.1
  have aligned := h.slots.2.2.1
  have enough : 24 * items.length + 24 ≤ 24 * capacity := by omega
  have small : 24 * items.length < 2 ^ 64 := by omega
  have last := h.entries items.length (by omega)
  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at last
  change Output.Holds m (array + word (24 * items.length)) ptr
    (ptr + word bytes.length) bytes at last
  have pos : stackEnd array (items ++ [(ptr, bytes)]) =
      array + word (24 * items.length) + 24 := by
    rw [stackEnd, length, Nat.mul_succ, word, word, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have start : stackEnd array (items ++ [(ptr, bytes)]) + -24 =
      array + word (24 * items.length) := by rw [pos, BitVec.add_assoc]; simp
  have endAt : stackEnd array (items ++ [(ptr, bytes)]) + -16 =
      array + word (24 * items.length) + 8 := by rw [pos, BitVec.add_assoc]; rfl
  dsimp only
  rw [start, endAt]
  refine ⟨?_, ?_, ?_, last.1.1, last.1.2.1, last⟩
  · intro equal
    have eq := congrArg BitVec.toNat equal
    have bound : 24 * (items.length + 1) < 2 ^ 64 := by omega
    have fit : array.toNat + 24 * (items.length + 1) < 2 ^ 64 := by omega
    rw [stackEnd, length, BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt fit] at eq
    omega
  · apply Spend.rvSlot h.slots.1.2.1 (by omega) _ (by decide)
    · rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
      omega
    · rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
      omega
  · have bound : 24 * items.length + 8 < 2 ^ 64 := by omega
    rw [BitVec.add_assoc, word, show (8 : Word) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add]
    exact Spend.rvSlot h.slots.1.2.1 (by omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]; omega) (by decide)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]; omega)

/-- With a successful interpreter result the verifier reads and
tests the last payload, regardless of the unused capacity. -/
theorem MainStack.test (h : MainStack p live m sp array capacity (items ++ [(ptr, bytes)]))
    (mapped : Text.Mapped base truthCode m) (access : Span p.readable sp 720)
    (aligned : sp.toNat % 8 = 0) (args : Live r sp guard regs) (ok : regs 10 = 1)
    (bound : bytes.length ≤ 520) (ex : TextAccess p base truthCode.size) :
    CheckedArrives p ⟨base + 328, regs, m⟩
      (TopChoice base sp guard r regs m (Script.castToBool bytes)) := by
  obtain ⟨ne, beginRead, endRead, start, finish, payload⟩ := h.last
  have endAt := h.header.2.1
  rw [BitVec.add_assoc] at endAt
  have data := h.owned.fresh (ptr := ptr) (bytes := bytes) (by simp)
  have view : ScriptRange m ptr (ptr + word bytes.length) bytes := by
    refine ⟨?_, by omega, payload.2⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show bytes.length < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt data.2.2.2.1
  exact topItem mapped access aligned args ok h.header.1 endAt ne beginRead endRead
    start finish view data.1.2.1 ex

end BtcLean.Impl.ISA.RV64.Verify
