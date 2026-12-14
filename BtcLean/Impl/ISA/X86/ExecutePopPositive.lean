import BtcLean.Impl.ISA.X86.ExecuteObserve
import BtcLean.Impl.ISA.X86.ExecutePositiveCondition

/-!
  # Testing a one-byte positive stack item on x86-64

  PopBool reads byte zero, checks for both zero and negative zero,
  then returns true to the final condition check.

  Checked claims:
  * Removing the item preserves the byte containing the number.
  * PopBool returns one with a nil error for 1 through 16.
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

/-- Popping the stack changes the depth and writes stack slots
without touching the byte named by the item header. -/
theorem Payload.pop (data : Payload p old vm buf n m) :
    Payload p old vm buf n (popped m (child old) vm) := by
  obtain ⟨value, access, stack, engine⟩ := data
  have depth := engine.storeField 296 8 (by decide)
  have slot := stack.storeField 280 8 (by decide)
  exact ⟨(depth.read_store _ _).trans ((slot.read_store _ _).trans
    ((toNip_framed _ _ _ _ stack).trans value)), access, stack, engine⟩

/-- PopBool returns true on a small positive byte to the
supplied caller link with the original frame pointer. -/
theorem leavePopPositiveAt {caller ret : Word}
    (mapped : Mapped btcdAMD64PopBoolBase btcdAMD64PopBool m)
    (ex : UserSpan p.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 296)
    (saved : readLE m (sp + 312) 8 = caller)
    (link : readLE m (sp + 320) 8 = ret)
    (user : ret.toNat < 2 ^ 47)
    (nil : r 7 = 0) (one : r 3 = 1) (ptr : r 0 = buf)
    (payload : UserSpan p.readable buf 1) (value : readLE m buf 1 = BitVec.ofNat 64 n)
    (lo : 0 < n) (hi : n ≤ 16) :
    RunToRet (some p) ⟨btcdAMD64PopBoolBase + 22, r, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.regs 4 = sp + 328 ∧
      t.regs 5 = caller ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = 1 ∧ t.regs 3 = 0 ∧ t.regs 1 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  x86_block mapped
  rw [one, ite_eq_right (by decide)]
  x86_block mapped
  have addr : (0 : Word) + (buf + (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 0)) = buf := by
    exact (BitVec.zero_add _).trans (BitVec.add_zero buf)
  rw [ptr, addr, value]
  refine ⟨payload, ?_⟩
  rw [ite_eq_right (by interval_cases n <;> decide)]
  x86_block mapped
  rw [one, ite_eq_right (by decide)]
  x86_block mapped
  rw [ite_eq_left (by interval_cases n <;> decide)]
  x86_block mapped
  x86_block mapped
  rw [top, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
  have target : (readLE m (sp + 320) 8).toNat < 2 ^ 47 := by rw [link]; exact user
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), target, link, rfl, saved⟩

/-- The linked loop reads the single byte. The value is nonzero
and differs from negative zero, so the Boolean result is true. -/
theorem leavePopPositive (mapped : Mapped btcdAMD64PopBoolBase btcdAMD64PopBool m)
    (ex : UserSpan p.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + 296)
    (saved : readLE m (sp + 312) 8 = sp + 368)
    (link : readLE m (sp + 320) 8 = btcdAMD64CheckErrorConditionBase + 314)
    (nil : r 7 = 0) (one : r 3 = 1) (ptr : r 0 = buf)
    (payload : UserSpan p.readable buf 1) (value : readLE m buf 1 = BitVec.ofNat 64 n)
    (lo : 0 < n) (hi : n ≤ 16) :
    RunToRet (some p) ⟨btcdAMD64PopBoolBase + 22, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CheckErrorConditionBase + 314 ∧ t.regs 4 = sp + 328 ∧
      t.regs 5 = sp + 368 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 0 = 1 ∧ t.regs 3 = 0 ∧ t.regs 1 = 0) :=
  leavePopPositiveAt mapped ex read top saved link (by decide) nil one ptr payload value lo hi


end BtcLean.Impl.ISA.X86.Execute
