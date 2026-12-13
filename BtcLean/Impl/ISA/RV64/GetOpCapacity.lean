import BtcLean.Impl.ISA.RV64.GetOpPayload
import BtcLean.Impl.ISA.Core.Copy

/-!
  # Capacity selection in the RV64 reader

  Clearing the vector leaves an empty range. A positive length therefore
  either needs a new buffer or can be copied entirely at the front of
  the existing buffer. An empty push needs neither operation.

  Checked claims:
  * Growth is selected exactly when the represented capacity falls short.
  * A zero-length push reaches the iterator update without a copy.
  * A positive length that fits reaches the copy loop with the original
    buffer and the checked payload span.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small)

set_option maxRecDepth 8192

variable {base vec src buf : Word} {w : Area} {m : Memory} {r initial : Nat → Word}
  {n cap : Nat} {op : UInt8}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The reader retains the opcode and output references and sets the
exact inputs to the selected growth, empty or reuse path. -/
def Selected (base vec src buf : Word) (w : Area) (initial : Nat → Word) (m : Memory)
    (op : UInt8) (n cap : Nat) (s : State) : Prop :=
  s.mem = m ∧ HeldAt vec w initial s.regs ∧ s.regs 19 = word op.toNat ∧ s.regs 20 = word n ∧
  if cap < n then
    s.pc = base + 300 ∧ s.regs 9 = src ∧ s.regs 23 = src + word n ∧
      s.regs 21 = word n
  else if n = 0 then
    s.pc = base + 182 ∧ s.regs 9 = src
  else
    s.pc = base + 492 ∧ s.regs 14 = src ∧ s.regs 15 = buf ∧ s.regs 11 = buf + word n

/-- Starting at the first vector load for a complete push, the linked
reader selects a path according to the payload length and capacity. -/
theorem capacity (hm : Mapped base coreRV64GetOp m)
    (held : HeldAt vec w initial r) (pos : readLE m w.iter 8 = src)
    (header : Output.Header m vec buf buf (buf + word cap))
    (capacityFits : cap < 2 ^ 64) (bound : n < 2 ^ 31)
    (opcode : r 19 = word op.toNat) (source : r 9 = src)
    (length : r 14 = word n) (size : r 20 = word n) :
    Arrives ⟨base + 118, r, m⟩
      (Selected base vec src buf w initial m op n cap) := by
  have ptr : r 13 = vec := held.2.2.2.1
  have count : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have capEq : (buf + word cap - buf).toNat = cap := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
    exact Nat.mod_eq_of_lt capacityFits
  rv_block hm
  rw [ptr, header.1, header.2.2, length, extend_small bound, capEq, count, source, size]
  by_cases grow : cap < n
  · rw [decide_eq_true grow, ite_eq_left rfl]
    refine ⟨_, .refl, rfl, held, opcode, size, ?_⟩
    rw [ite_eq_left grow]
    exact ⟨rfl, source, rfl, rfl⟩
  rw [decide_eq_false grow, ite_eq_right (by decide : false ≠ true)]
  rv_block hm
  simp only [ptr, header.2.1, BitVec.sub_self, count]
  by_cases empty : n = 0
  · subst n
    rw [ite_eq_right (by decide)]
    rv_block hm
    simp only [source, show word 0 = 0 by rfl, addZero, beq_self_eq_true, ↓reduceIte]
    rv_block hm
    rv_block hm
    simp only [held.2.1, pos, beq_self_eq_true, ↓reduceIte]
    refine ⟨_, .refl, rfl, held, opcode, size, ?_⟩
    rw [ite_eq_right grow, ite_eq_left rfl]
    exact ⟨rfl, rfl⟩
  have diff : src + word n ≠ src := by
    have h := mt (Copy.ptr_eq src bound (Nat.zero_le n)).mp empty
    simpa [word] using h
  rw [ite_eq_left (by simp; omega)]
  rv_block hm
  simp only [source, show (0#64 <<< 32) >>> 32 = 0 by rfl,
    addZero, beq_self_eq_true, ↓reduceIte]
  rv_block hm
  simp only [size, show (word n - 0) = word n by simp, BitVec.add_comm (word n) buf]
  rw [ite_eq_right (by simpa using diff)]
  refine ⟨_, .refl, rfl, held, opcode, size, ?_⟩
  rw [ite_eq_right grow, ite_eq_right empty]
  exact ⟨rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.GetOp
