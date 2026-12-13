import BtcLean.Impl.ISA.Success
import BtcLean.Impl.ISA.X86.OneByte
import BtcLean.Impl.ISA.X86.Push
import BtcLean.Impl.ISA.X86.Payload

/-!
  # Every successful token on x86-64

  The caller specifies the result of the independent reader. Its opcode
  determines the machine path without any extra width or length input.

  Checked claims:
  * With sufficient stack and the barrier disabled, a successful parse
    implies a true return, the published token, the exact suffix and
    preservation of all reads outside the receiver and touched stack slots.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Apart DisjointRead
  readLE_store64 read_after_spill)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

open BtcLean.Script

set_option maxRecDepth 8192

/-- The scanner may rely on every read disjoint from the receiver and
the three stack slots used by a successful call. -/
def Preserves (r : Nat → Word) (before after : Memory) : Prop :=
  ∀ (a : Word) (n : Nat), DisjointRead (r 0) 88 a n → Apart (r 4 - 8) a n →
    Apart (frame (r 4) + 120) a n → Apart (frame (r 4) + 72) a n →
    readLE after a n = readLE before a n

/-- Given a successful read at the current cursor, Next returns true,
publishes the opcode and complete payload, and represents the exact suffix.
It restores the caller's frame and preserves disjoint memory. -/
theorem returns_of_read (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (ret : DisjointRead (r 0) 88 (r 4) 8)
    (input : Input m (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap)
    (link : StackSlot (r 4 - 8) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (spill : StackSlot (frame (r 4) + 120) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (safe : OutsideTables (r 0) 88 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (extra : Apart (frame (r 4) + 120) btcdAMD64NextBase btcdAMD64Next.size)
    (recordSlot : StackSlot (frame (r 4) + 72) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (recordCode : Apart (frame (r 4) + 72) btcdAMD64NextBase btcdAMD64Next.size)
    (low : r 46 = 0) (high : r 47 = 0)
    {token : Token} {rest : List UInt8}
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    Finishes ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
      Preserves r m t.mem ∧
      Published m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
        btcdAMD64Barrier bytes pos cap token rest) := by
  have advance (a : Word) (n : Nat) (obj : DisjointRead (r 0) 88 a n)
      (saved : Apart (r 4 - 8) a n) : readLE (advanced r m) a n = readLE m a n :=
    read_advanced saved (obj.storeField 32 4 (by decide)) m _ _
  rcases success_cases input.view lt parsed with one | ⟨lo, small, full⟩ | ⟨k, pref, full⟩
  · have run := returns_one_of_barrier_disabled r f m fs data bytes pos lt bound mapped stack
      code link.1 input.view input.live link.2.1 safe text input.clear flag link.2.2
      input.disabled low high ret one
    obtain ⟨before, after, path, last, step, dest, rsp, saved, g, seg, l, h, ok, mem, result⟩ := run
    refine ⟨before, after, path, last, step, dest, rsp, saved, g, seg,
      l.trans low.symm, h.trans high.symm, ok, ?_, ?_⟩
    · intro a n obj link' _ _
      rw [mem, oneMemory_read obj, advance a n obj link']
    · apply published_one lt parsed _ flag mem result
      exact input.advanced link safe flag _ _
  · have run := returns_direct r f m fs data bytes pos cap lt bound fits limit
      mapped stack ret input link spill safe flag code text extra lo small full
    obtain ⟨before, after, path, last, step, dest, rsp, saved, g, seg, l, h, ok, mem, result⟩ := run
    refine ⟨before, after, path, last, step, dest, rsp, saved, g, seg, l, h, ok, ?_, ?_⟩
    · intro a n obj link' spill' _
      rw [mem, read_push obj, spill'.read_store, advance a n obj link']
    · exact published_slice parsed (by omega)
        (by omega : pos + 1 + bytes[pos].toNat ≤ bytes.length) result
  · have run := returns_prefixed r f m fs data bytes pos cap k lt bound fits limit
      mapped stack ret input link spill safe flag code text extra
      recordSlot recordCode pref full
    obtain ⟨before, after, path, last, step, dest, rsp, saved, g, seg, l, h, ok, mem, result⟩ := run
    refine ⟨before, after, path, last, step, dest, rsp, saved, g, seg, l, h, ok, ?_, ?_⟩
    · intro a n obj link' spill' record'
      rw [mem, read_slice obj, record'.read_store, spill'.read_store, advance a n obj link']
    · exact published_slice parsed (by omega) full result

end BtcLean.Impl.ISA.X86.Next
