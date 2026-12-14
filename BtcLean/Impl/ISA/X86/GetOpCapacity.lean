import BtcLean.Impl.ISA.X86.GetOpPayload
import BtcLean.Impl.ISA.Core.Copy

/-!
  # Capacity selection in the x86-64 reader

  Clearing the vector leaves an empty range. A positive length therefore
  either needs a new buffer or can be copied entirely at the front of
  the existing buffer. An empty push needs neither operation.

  Checked claims:
  * Growth is selected exactly when the represented capacity falls short.
  * A zero-length push reaches the iterator update without a copy.
  * A positive length that fits reaches the copy loop with the original
    buffer and the checked payload span.
  * A supplied map checks the three header loads and the iterator reload.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 8192

variable {base vec src buf fs : Word} {w : Area} {m : Memory} {r : Nat → Word}
  {n cap : Nat} {op : UInt8}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The reader retains the opcode and output references and sets the
exact inputs to the selected growth, empty or reuse path. -/
def Selected (base vec src buf fs : Word) (w : Area) (m : Memory)
    (op : UInt8) (n cap : Nat) (s : State) : Prop :=
  s.mem = m ∧ HeldAt vec w s.regs ∧ s.fsBase = fs ∧ s.regs 14 = word op.toNat ∧ s.regs 15 = word n ∧
  if cap < n then
    s.pc = base + 384 ∧ s.regs 13 = src ∧ s.regs 6 = src + word n ∧
      s.regs 8 = word n ∧ s.regs 1 = word n
  else if n = 0 then
    s.pc = base + 262 ∧ s.regs 13 = src
  else
    s.pc = base + 640 ∧ s.regs 8 = src ∧ s.regs 1 = buf ∧ s.regs 0 = 0 ∧ s.regs 9 = word n

/-- The reader checks access to the header and cursor before selecting
growth, a zero-length push or a copy into the existing allocation. -/
theorem capacityWithAccess {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (access : Need mode (fun a => UserSpan a.readable vec 24 ∧ UserSpan a.readable w.iter 8))
    (f : Flags) (hm : Mapped base coreAMD64GetOp m)
    (held : HeldAt vec w r) (pos : readLE m w.iter 8 = src)
    (header : Output.Header m vec buf buf (buf + word cap))
    (capacityFits : cap < 2 ^ 64) (bound : n < 2 ^ 31)
    (opcode : r 14 = word op.toNat) (source : r 13 = src)
    (length : r 1 = word n) (size : r 15 = word n) :
    ArrivesWith mode ⟨base + 165, r, f, m, fs⟩
      (Selected base vec src buf fs w m op n cap) := by
  have ptr : r 3 = vec := held.2.2.2
  have count : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have capEq : (buf + word cap - buf).toNat = cap := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
    exact Nat.mod_eq_of_lt capacityFits
  x86_block hm
  simp only [zeroAdd, addZero, ptr, header.1, header.2.2, length, extend_small bound,
    capEq, count, source, size]
  refine ⟨fun a h => by simpa using (access a h).1.field 0 8 (by decide),
    fun a h => (access a h).1.field 16 8 (by decide), ?_⟩
  by_cases grow : cap < n
  · rw [decide_eq_true grow, ite_eq_left rfl]
    refine ArrivesWith.refl ?_ ⟨rfl, held, rfl, opcode, size, ?_⟩
    · exact (fun a h => ((ex a h).2 384 (by decide +kernel)).1)
    rw [ite_eq_left grow]
    exact ⟨rfl, source, rfl, rfl, length⟩
  rw [decide_eq_false grow, ite_eq_right (by decide : false ≠ true)]
  x86_block hm
  simp only [zeroAdd, ptr, header.2.1, BitVec.sub_self, count]
  refine ⟨fun a h => (access a h).1.field 8 8 (by decide), ?_⟩
  by_cases empty : n = 0
  · subst n
    rw [ite_eq_right (by decide)]
    x86_block hm
    simp only [source, show word 0 = 0 by rfl, beq_self_eq_true, ↓reduceIte]
    x86_block hm
    rw [ite_eq_left (by simp)]
    x86_block hm 262
    simp only [zeroAdd, addZero, held.2.1, pos]
    refine ⟨fun a h => (access a h).2, ?_⟩
    refine ArrivesWith.refl ?_ ⟨rfl, held, rfl, opcode, size, ?_⟩
    · exact (fun a h => ((ex a h).2 262 (by decide +kernel)).1)
    rw [ite_eq_right grow, ite_eq_left rfl]
    exact ⟨rfl, rfl⟩
  have diff : src + word n ≠ src := by
    have h := mt (Copy.ptr_eq src bound (Nat.zero_le n)).mp empty
    simpa [word] using h
  rw [ite_eq_left (by simp; omega)]
  x86_block hm
  simp only [zeroAdd, source, show ((0#64).truncate 32).zeroExtend 64 = 0 by rfl,
    addZero, beq_self_eq_true, ↓reduceIte]
  x86_block hm
  simp only [size, show word n - 0 = word n by simp]
  rw [ite_eq_right (by simpa using Ne.symm diff)]
  x86_block hm 640
  refine ArrivesWith.refl ?_ ⟨rfl, held, rfl, opcode, size, ?_⟩
  · exact (fun a h => ((ex a h).2 640 (by decide +kernel)).1)
  rw [ite_eq_right grow, ite_eq_right empty]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Starting at the first vector load for a complete push, the linked
reader selects a path according to the payload length and capacity. -/
theorem capacity (f : Flags) (hm : Mapped base coreAMD64GetOp m)
    (held : HeldAt vec w r) (pos : readLE m w.iter 8 = src)
    (header : Output.Header m vec buf buf (buf + word cap))
    (capacityFits : cap < 2 ^ 64) (bound : n < 2 ^ 31)
    (opcode : r 14 = word op.toNat) (source : r 13 = src)
    (length : r 1 = word n) (size : r 15 = word n) :
    Arrives ⟨base + 165, r, f, m, fs⟩
      (Selected base vec src buf fs w m op n cap) :=
  capacityWithAccess (mode := none) (by simp [Need]) (by simp [Need])
    f hm held pos header capacityFits bound opcode source length size

end BtcLean.Impl.ISA.X86.GetOp
