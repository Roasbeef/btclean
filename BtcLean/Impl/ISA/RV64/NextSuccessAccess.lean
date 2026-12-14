import BtcLean.Impl.ISA.RV64.NextDirectAccess
import BtcLean.Impl.ISA.RV64.NextPrefixAccess
import BtcLean.Impl.ISA.RV64.Success
import BtcLean.Impl.ISA.TokenSlice

/-!
  # Checked success for every RV64 token

  The successful result of Token.read determines which fetched path
  runs. The parser needs the second error word to remain zero, in
  addition to the slice, cursor and frame guarantees for other callers.

  Checked claims:
  * All successful reads give checked returns with the published
    token, exact remaining suffix and incremented ordinal.
  * The data pointer, length and capacity match the token's width.
  * Neither error word changes and all writes are confined to the
    receiver, link and receiver spill.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {r : Nat → Word} {m : Memory} {data : Word} {bytes : List UInt8}
  {pos cap : Nat} {lt : pos < bytes.length}

private theorem keptPayload (h : PushAccess p r m data bytes pos cap lt) :
    readLE (advanced r m) (r 10 + 80) 8 = readLE m (r 10 + 80) 8 :=
  read_advanced (h.link.1.field 80 8 (by decide))
    (DisjointRead.atOffsets _ (by decide)) _ _ _

private theorem keptSlice (h : PushAccess p r m data bytes pos cap lt)
    (ptr addr : Word) (start n : Nat) :
    readLE (publishSlice (spilled r m) (r 10) ptr addr start n cap) (r 10 + 80) 8 =
      readLE m (r 10 + 80) 8 := by
  simp (disch := decide) only [publishSlice, setOpcode, setLengths, store64,
    DisjointRead.read_field]
  exact ((h.spill.1.field 80 8 (by decide)).read_store _ _).trans (keptPayload h)

/-- Given a successful independent read, Next returns true with the
corresponding token, suffix and data slice. Both error words and reads outside
the receiver and the two stack slots are preserved. -/
theorem checked_readSlice (h : PushAccess p r m data bytes pos cap lt)
    {token : Script.Token} {rest : List UInt8}
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    Returns p ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      Preserves r m t.mem ∧ readLE t.mem (r 10 + 80) 8 = readLE m (r 10 + 80) 8 ∧
      Published m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        btcdRV64Barrier bytes pos cap token rest ∧
      SliceHeader t.mem (r 10) data pos cap token) := by
  have advance (a : Word) (n : Nat) (obj : DisjointRead (r 10) 88 a n)
      (saved : Apart (frame (r 2)) a n) : readLE (advanced r m) a n = readLE m a n :=
    read_advanced saved (obj.storeField 32 4 (by decide)) m _ _
  rcases success_cases h.input.view lt parsed with one | ⟨lo, small, full⟩ | ⟨k, pref, full⟩
  · have run := checked_one r m data bytes pos lt h.bound h.entry h.lookup h.write h.barrier
      h.mapped h.stack h.code h.link.1 h.aligned h.input.view h.input.live h.link.2.1 h.safe
      h.text h.input.clear h.flag h.link.2.2 h.input.disabled one
    obtain ⟨before, after, path, last, step, dest, saved, rsp, g, ok, mem, result⟩ := run
    refine ⟨before, after, path, last, step, dest, saved, rsp, g, ok, ?_, ?_, ?_, ?_⟩
    · intro a n obj link' _
      rw [mem, oneMemory_read obj, advance a n obj link']
    · rw [mem]
      simp (disch := decide) only [oneMemory, BtcLean.Impl.Btcd.RiscV.Tokenizer.publishOne,
        BtcLean.Impl.Btcd.RiscV.Tokenizer.advanceCursor, store64, DisjointRead.read_field]
      exact keptPayload h
    · apply published_one lt parsed _ h.flag mem result
      exact h.input.advanced h.link h.safe h.flag _ _
    · exact sliceHeader_one parsed one result
  · obtain ⟨before, after, path, last, step, dest, saved, rsp, g, ok, mem, result⟩ :=
      checked_direct h lo small full
    refine ⟨before, after, path, last, step, dest, saved, rsp, g, ok, ?_, ?_, ?_, ?_⟩
    · intro a n obj link' spill'
      rw [mem, read_push obj, spilled, spill'.read_store, advance a n obj link']
    · rw [mem]
      exact keptSlice h _ _ _ _
    · exact published_slice parsed (by omega)
        (by omega : pos + 1 + bytes[pos].toNat ≤ bytes.length) result
    · exact sliceHeader_direct parsed lo small result
  · obtain ⟨before, after, path, last, step, dest, saved, rsp, g, ok, mem, result⟩ :=
      checked_prefixed h pref full
    refine ⟨before, after, path, last, step, dest, saved, rsp, g, ok, ?_, ?_, ?_, ?_⟩
    · intro a n obj link' spill'
      rw [mem, read_slice obj, spilled, spill'.read_store, advance a n obj link']
    · rw [mem]
      exact keptSlice h _ _ _ _
    · exact published_slice parsed (by omega) full result
    · exact sliceHeader_prefixed parsed pref result

/-- Given a successful independent read, Next returns true with the
corresponding token and suffix. Both error words and all reads outside
the receiver and the two stack slots are preserved. -/
theorem checked_of_read (h : PushAccess p r m data bytes pos cap lt)
    {token : Script.Token} {rest : List UInt8}
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    Returns p ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      Preserves r m t.mem ∧ readLE t.mem (r 10 + 80) 8 = readLE m (r 10 + 80) 8 ∧
      Published m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        btcdRV64Barrier bytes pos cap token rest) := by
  obtain ⟨before, after, path, ret, step, dest, saved, stack, thread, yes, kept, err, result, _⟩ :=
    checked_readSlice h parsed
  exact ⟨before, after, path, ret, step, dest, saved, stack, thread, yes, kept, err, result⟩

end BtcLean.Impl.ISA.RV64.Next
