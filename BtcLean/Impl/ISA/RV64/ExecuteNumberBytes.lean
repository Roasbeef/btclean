import BtcLean.Impl.ISA.RV64.ExecuteNumberEntry

/-!
  # Encoding small positive Script numbers in RV64 PushInt

  The loop uses a single byte for 1 through 16. The high bit is
  clear and there is no sign byte. The stack receives the resulting
  slice with the original capacity.

  Checked claims:
  * The loop writes the low byte once and stops.
  * The sign tests leave a one-byte slice with capacity nine.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm buf : Word} {n : Nat}

/-- A single byte preserves the entire small number. -/
theorem numberByte (m : Memory) (buf : Word) (bound : n ≤ 16) :
    readLE (storeLE 1 m buf (BitVec.ofNat 64 n)) buf 1 = BitVec.ofNat 64 n := by
  rw [readByte]
  simp only [storeLE, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_lt_one, ↓reduceIte]
  interval_cases n <;> decide

private theorem byteOffset (buf : Word) : 1#64 + (-1#64 + buf) = buf := by
  rw [← BitVec.add_assoc, show 1#64 + -1#64 = 0#64 from rfl, BitVec.zero_add]

/-- The first loop iteration appends the magnitude to the fresh
buffer. Shifting right by eight produces zero for each small number. -/
theorem encodeNumber (mapped : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (ex : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (safe : DisjointRead buf 1 btcdRV64PushIntBase btcdRV64PushInt.size)
    (write : DataAccess p.writable buf 1) (read : DataAccess p.readable (sp + 104) 8)
    (stack : r 2 = sp) (ptr : r 10 = buf)
    (val : readLE m (sp + 104) 8 = BitVec.ofNat 64 n) (lo : 0 < n) (hi : n ≤ 16) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 74, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 290 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = buf ∧ t.regs 6 = 9 ∧ t.regs 7 = 1 ∧
      t.mem = storeLE 1 m buf (BitVec.ofNat 64 n)) := by
  rv_block mapped
  rw [stack, val]
  refine ⟨read, ?_⟩
  rv_block mapped
  rw [ite_eq_right (by interval_cases n <;> decide)]
  rv_block mapped
  rv_block mapped
  simp only [ptr, BitVec.ofNat_eq_ofNat, byteOffset]
  refine ⟨write, ?_⟩
  have next := mapped.afterStore 1 (BitVec.ofNat 64 n) safe
  rv_block next
  rw [ite_eq_left (by interval_cases n <;> decide)]
  exact ⟨_, .refl, rfl, stack, rfl, ptr, rfl, rfl, rfl⟩

/-- The encoded byte has no sign bit and the original number is
nonnegative. The slice handed to the stack has length one. -/
theorem numberSlice (mapped : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (ex : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (read : Span p.readable sp 144) (align : sp.toNat % 8 = 0)
    (payload : DataAccess p.readable buf 1)
    (stack : r 2 = sp) (ptr : r 10 = buf) (cap : r 6 = 9) (len : r 7 = 1)
    (byte : readLE m buf 1 = BitVec.ofNat 64 n)
    (val : readLE m (sp + 136) 8 = BitVec.ofNat 64 n)
    (recv : readLE m (sp + 128) 8 = vm + 288) (hi : n ≤ 16) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 290, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 90 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = vm + 288 ∧ t.regs 5 = buf ∧ t.regs 6 = 1 ∧ t.regs 7 = 9 ∧
      t.mem = m) := by
  rv_block mapped
  rw [len, ite_eq_right (by decide)]
  rv_block mapped
  simp only [ptr, BitVec.ofNat_eq_ofNat, byteOffset, byte]
  refine ⟨payload, ?_⟩
  rw [ite_eq_left (by interval_cases n <;> decide)]
  rv_block mapped
  rw [stack, val]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by interval_cases n <;> decide)]
  rv_block mapped
  rw [stack, recv]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, stack, rfl, rfl, ptr, len, cap, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
