import BtcLean.Impl.ISA.Success
import BtcLean.Impl.ISA.RV64.OneByte
import BtcLean.Impl.ISA.RV64.Push
import BtcLean.Impl.ISA.RV64.Payload

/-!
  # Every successful token on RV64

  The caller specifies the result of the independent reader. Its opcode
  determines the machine path without any extra width or length input.

  Checked claims:
  * With sufficient stack and the barrier disabled, a successful parse
    implies a true return, the published token, the exact suffix and
    preservation of all reads outside the receiver and touched stack slots.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

open BtcLean.Script

set_option maxRecDepth 8192

/-- The scanner may rely on every read disjoint from the receiver and
the two stack slots used by a successful call. -/
def Preserves (r : Nat → Word) (before after : Memory) : Prop :=
  ∀ (a : Word) (n : Nat), DisjointRead (r 10) 88 a n → Apart (frame (r 2)) a n →
    Apart (frame (r 2) + 112) a n → readLE after a n = readLE before a n

/-- Given a successful read at the current cursor, Next returns true,
publishes the opcode and complete payload, and represents the exact suffix.
It restores the caller's frame and preserves disjoint memory. -/
theorem returns_of_read (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (aligned : r 1 &&& ~~~1 = r 1)
    (input : Input m (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap)
    (link : StackSlot (frame (r 2)) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (spill : StackSlot (frame (r 2) + 112) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (extra : Apart (frame (r 2) + 112) btcdRV64NextBase btcdRV64Next.size)
    {token : Token} {rest : List UInt8}
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    Finishes ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      Preserves r m t.mem ∧
      Published m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        btcdRV64Barrier bytes pos cap token rest) := by
  have advance (a : Word) (n : Nat) (obj : DisjointRead (r 10) 88 a n)
      (saved : Apart (frame (r 2)) a n) : readLE (advanced r m) a n = readLE m a n :=
    read_advanced saved (obj.storeField 32 4 (by decide)) m _ _
  rcases success_cases input.view lt parsed with one | ⟨lo, small, full⟩ | ⟨k, pref, full⟩
  · have run := returns_one_of_barrier_disabled r m data bytes pos lt bound mapped stack
      code link.1 aligned input.view input.live link.2.1 safe text input.clear flag link.2.2
      input.disabled one
    obtain ⟨before, after, path, last, step, dest, saved, rsp, g, ok, mem, result⟩ := run
    refine ⟨before, after, path, last, step, dest, saved, rsp, g, ok, ?_, ?_⟩
    · intro a n obj link' _
      rw [mem, oneMemory_read obj, advance a n obj link']
    · apply published_one lt parsed _ flag mem result
      exact input.advanced link safe flag _ _
  · have run := returns_direct r m data bytes pos cap lt bound fits limit
      mapped stack aligned input link spill safe flag code text extra lo small full
    obtain ⟨before, after, path, last, step, dest, saved, rsp, g, ok, mem, result⟩ := run
    refine ⟨before, after, path, last, step, dest, saved, rsp, g, ok, ?_, ?_⟩
    · intro a n obj link' spill'
      rw [mem, read_push obj, spill'.read_store, advance a n obj link']
    · exact published_slice parsed (by omega)
        (by omega : pos + 1 + bytes[pos].toNat ≤ bytes.length) result
  · have run := returns_prefixed r m data bytes pos cap k lt bound fits limit
      mapped stack aligned input link spill safe flag code text extra pref full
    obtain ⟨before, after, path, last, step, dest, saved, rsp, g, ok, mem, result⟩ := run
    refine ⟨before, after, path, last, step, dest, saved, rsp, g, ok, ?_, ?_⟩
    · intro a n obj link' spill'
      rw [mem, read_slice obj, spill'.read_store, advance a n obj link']
    · exact published_slice parsed (by omega) full result

end BtcLean.Impl.ISA.RV64.Next
