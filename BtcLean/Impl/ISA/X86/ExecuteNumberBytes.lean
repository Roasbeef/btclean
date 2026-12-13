import BtcLean.Impl.ISA.X86.ExecuteNumberStack
import BtcLean.Impl.ISA.RV64.ExecuteNumberBytes

/-!
  # Small positive Script numbers in the linked x86-64 PushInt

  The byte loop writes once for every positive constant opcode.
  Neither the magnitude nor the sign requires an extra byte.

  Checked claims:
  * The stored byte is exactly the decoded number.
  * The slice entering the stack append has length one and capacity nine.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf : Word} {s t start : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat}

private theorem zeroBase (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem byteAddress (x : Word) : 1 + (x + -1) = x := by
  rw [BitVec.add_comm 1, BitVec.add_assoc, show (-1 : Word) + 1 = 0 from rfl]
  exact BitVec.add_zero x

/-- After makeslice returns, PushInt reloads its argument, stores its
low byte once and leaves the loop with one byte of magnitude. -/
theorem encodeNumber (mapped : Mapped btcdAMD64PushIntBase btcdAMD64PushInt m)
    (ex : UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (safe : DisjointRead buf 1 btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (write : UserSpan p.writable buf 1) (read : UserSpan p.readable sp 192)
    (stack : r 4 = sp + 8) (ptr : r 0 = buf)
    (val : readLE m (sp + 136#64) 8 = BitVec.ofNat 64 n) (lo : 0 < n) (hi : n ≤ 16) :
    CheckedArrives p ⟨btcdAMD64PushIntBase + 55, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PushIntBase + 345 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = buf ∧ t.regs 2 = 9 ∧ t.regs 1 = 1 ∧ t.regs 7 = BitVec.ofNat 64 n ∧
      t.mem = storeLE 1 m buf (BitVec.ofNat 64 n)) := by
  x86_block mapped
  simp only [zeroBase, stack, BitVec.add_assoc, BitVec.reduceAdd, val]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by interval_cases n <;> decide)]
  simp only [eq_self, true_and, BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceOfInt]
  x86_block mapped
  rw [ite_eq_right (by interval_cases n <;> decide)]
  x86_block mapped
  x86_block mapped
  simp only [zeroBase, ptr, show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0 from rfl,
    byteAddress]
  refine ⟨write, ?_⟩
  have after := mapped.afterStore 1 (BitVec.ofNat 64 n) safe
  x86_block after
  rw [ite_eq_left (by interval_cases n <;> decide)]
  refine ⟨?_, _, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, ptr, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The high bit of the saved byte is clear and the argument is
positive. The linked sign tests therefore leave the one-byte slice
unchanged and reload the receiver for the stack append. -/
theorem numberSlice (mapped : Mapped btcdAMD64PushIntBase btcdAMD64PushInt m)
    (ex : UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size)
    (read : UserSpan p.readable sp 192) (payload : UserSpan p.readable buf 1)
    (stack : r 4 = sp + 8) (ptr : r 0 = buf) (cap : r 2 = 9) (len : r 1 = 1)
    (val : r 7 = BitVec.ofNat 64 n) (byte : readLE m buf 1 = BitVec.ofNat 64 n)
    (receiver : readLE m (sp + 128#64) 8 = vm + 288) (hi : n ≤ 16) :
    CheckedArrives p ⟨btcdAMD64PushIntBase + 345, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PushIntBase + 97 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧ t.regs 1 = buf ∧ t.regs 2 = 1 ∧ t.regs 3 = 9 ∧ t.mem = m) := by
  x86_block mapped
  simp only [zeroBase, len]
  rw [ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroBase, len, ptr, byteAddress, byte]
  refine ⟨payload, ?_⟩
  rw [ite_eq_left (by interval_cases n <;> decide)]
  x86_block mapped
  rw [val, ite_eq_left (by interval_cases n <;> decide)]
  x86_block mapped
  simp only [zeroBase, stack, BitVec.add_assoc, BitVec.reduceAdd, receiver]
  refine ⟨Spend.xSlot read (by decide), ?_, _, .refl, rfl, stack, rfl, rfl, rfl, rfl,
    rfl, rfl, ptr, len, cap, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
