import BtcLean.Impl.ISA.X86.NextDirectAccess
import BtcLean.Impl.ISA.X86.NextPrefixAccess
import BtcLean.Impl.ISA.X86.Success
import BtcLean.Impl.ISA.TokenSlice

/-!
  # Checked returns for every successful token on x86-64

  The caller specifies the result of the independent reader. Its opcode
  determines the machine path without any extra width or length input.

  Checked claims:
  * The published slice has the exact pointer, length and capacity.
  * Both error words and the caller frame survive all checked returns.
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

open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {r : Nat → Word} {m : Memory} {data : Word}
  {bytes : List UInt8} {pos cap : Nat} {lt : pos < bytes.length}

private theorem keptPayload (h : PushAccess p r m data bytes pos cap lt) :
    readLE (advanced r m) (r 0 + 80) 8 = readLE m (r 0 + 80) 8 :=
  read_advanced (h.link.1.field 80 8 (by decide))
    (DisjointRead.atOffsets _ (by decide)) _ _ _

/-- Every successful read publishes the complete slice header for
the token and preserves the caller and error data word. -/
theorem checked_readSlice (h : PushAccess p r m data bytes pos cap lt)
    (f : Flags) (fs : Word)
    {token : Token} {rest : List UInt8}
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    Returns p ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
      Preserves r m t.mem ∧ readLE t.mem (r 0 + 80) 8 = readLE m (r 0 + 80) 8 ∧
      Published m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
        btcdAMD64Barrier bytes pos cap token rest ∧
      SliceHeader t.mem (r 0) data pos cap token) := by
  have advance (a : Word) (n : Nat) (obj : DisjointRead (r 0) 88 a n)
      (saved : Apart (r 4 - 8) a n) : readLE (advanced r m) a n = readLE m a n :=
    read_advanced saved (obj.storeField 32 4 (by decide)) m _ _
  rcases success_cases h.input.view lt parsed with one | ⟨lo, small, full⟩ | ⟨k, pref, full⟩
  · have run := checked_one r f m fs data bytes pos lt h.bound h.entry h.write h.lookup
      h.barrier h.canonical h.mapped h.stack h.code h.link.1 h.input.view h.input.live h.link.2.1
      h.safe h.text h.input.clear h.flag h.link.2.2 h.input.disabled h.zero.1 h.zero.2 h.ret one
    obtain ⟨before, after, path, last, step, dest, rsp, saved, g, seg, l, hi, ok, mem,
      result⟩ := run
    refine ⟨before, after, path, last, step, dest, rsp, saved, g, seg,
      l.trans h.zero.1.symm, hi.trans h.zero.2.symm, ok, ?_, ?_, ?_, ?_⟩
    · intro a n obj link' _ _
      rw [mem, oneMemory_read obj, advance a n obj link']
    · rw [mem]
      simp (disch := decide) only [oneMemory, BtcLean.Impl.Btcd.RiscV.Tokenizer.publishOne,
        BtcLean.Impl.Btcd.RiscV.Tokenizer.advanceCursor, store64, DisjointRead.read_field]
      exact keptPayload h
    · apply published_one lt parsed _ h.flag mem result
      exact h.input.advanced h.link h.safe h.flag _ _
    · exact sliceHeader_one parsed one result
  · have run := checked_direct h f fs lo small full
    obtain ⟨before, after, path, last, step, dest, rsp, saved, g, seg, l, hi, ok, mem,
      result⟩ := run
    refine ⟨before, after, path, last, step, dest, rsp, saved, g, seg, l, hi, ok, ?_, ?_, ?_, ?_⟩
    · intro a n obj link' spill' _
      rw [mem, read_push obj, spill'.read_store, advance a n obj link']
    · rw [mem]
      simp (disch := decide) only [pushMemory, publishSlice, setOpcode, setLengths,
        store64, DisjointRead.read_field]
      exact ((h.spill.1.field 80 8 (by decide)).read_store _ _).trans (keptPayload h)
    · exact published_slice parsed (by omega)
        (by omega : pos + 1 + bytes[pos].toNat ≤ bytes.length) result
    · exact sliceHeader_direct parsed lo small result
  · have run := checked_prefixed h f fs pref full
    obtain ⟨before, after, path, last, step, dest, rsp, saved, g, seg, l, hi, ok, mem,
      result⟩ := run
    refine ⟨before, after, path, last, step, dest, rsp, saved, g, seg, l, hi, ok, ?_, ?_, ?_, ?_⟩
    · intro a n obj link' spill' record'
      rw [mem, read_slice obj, record'.read_store, spill'.read_store, advance a n obj link']
    · rw [mem]
      simp (disch := decide) only [publishSlice, setOpcode, setLengths,
        store64, DisjointRead.read_field]
      exact ((h.recordSlot.1.field 80 8 (by decide)).read_store _ _).trans
        (((h.spill.1.field 80 8 (by decide)).read_store _ _).trans (keptPayload h))
    · exact published_slice parsed (by omega) full result
    · exact sliceHeader_prefixed parsed pref result

/-- Every successful read returns true with the corresponding token,
remaining suffix, preserved error data word and restored caller. -/
theorem checked_of_read (h : PushAccess p r m data bytes pos cap lt)
    (f : Flags) (fs : Word)
    {token : Token} {rest : List UInt8}
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    Returns p ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
      Preserves r m t.mem ∧ readLE t.mem (r 0 + 80) 8 = readLE m (r 0 + 80) 8 ∧
      Published m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
        btcdAMD64Barrier bytes pos cap token rest) := by
  obtain ⟨before, t, path, ret, last, dest, rsp, saved, g, seg, lo, hi, ok, kept, err,
    result, _⟩ := checked_readSlice h f fs parsed
  exact ⟨before, t, path, ret, last, dest, rsp, saved, g, seg, lo, hi, ok, kept, err, result⟩

end BtcLean.Impl.ISA.X86.Next
