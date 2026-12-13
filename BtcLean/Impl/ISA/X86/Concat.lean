import BtcLean.Impl.ISA.X86.Malformed

/-!
  # The first x86-64 runtime call after a malformed push

  All three error blocks concatenate a message from four strings.
  The two outer strings are fixed. A name comes from the selected
  record, and the third string distinguishes the payload check.

  Checked claims:
  * From a failed read at a live cursor, execution reaches concatstring4
    with the correct arguments and return address for the error branch.
  * The trace stops at entry to the runtime. It assumes no runtime result.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- The return address after the error message has been assembled. -/
def afterConcat : PushFailure → Word
  | .direct => btcdAMD64NextBase + 393
  | .header => btcdAMD64NextBase + 1110
  | .payload => btcdAMD64NextBase + 747

/-- The four Go string arguments include the selected opcode name from
the live record. Only a decoded length failure uses the shorter message. -/
def ConcatArgs (m : Memory) (sp bp g lo hi : Word) (op : UInt8) (why : PushFailure)
    (cur : Nat → Word) : Prop :=
  let ptr := record btcdAMD64OpcodesBase op
  cur 4 = sp - 8 ∧ cur 5 = bp ∧ cur 14 = g ∧ cur 46 = lo ∧ cur 47 = hi ∧
  cur 0 = 0 ∧ cur 3 = 0xaaf96f ∧ cur 1 = 7 ∧
  cur 7 = readLE m (ptr + 8) 8 ∧ cur 6 = readLE m (ptr + 16) 8 ∧
  cur 8 = (match why with | .payload => 0xacd1ce | _ => 0xacf344) ∧
  cur 9 = (match why with | .payload => 35 | _ => 37) ∧
  cur 10 = 0xab5029 ∧ cur 11 = 13

/-- The linked CALL enters concatstring4 with all arguments and pushes
the matching return address. The frame and goroutine are preserved. -/
theorem enter_concat {r : Nat → Word} {m : Memory} {fs : Word} {op : UInt8}
    {why : PushFailure} {s : State} (bad : AtError r m fs op why s)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next s.mem) :
    Arrives s (fun t => t.pc = btcdAMD64ConcatString4Base ∧ t.fsBase = fs ∧
      t.mem = store64 s.mem (frame (r 4) - 8) (afterConcat why) ∧
      ConcatArgs s.mem (frame (r 4)) (r 4 - 8) (r 14) (r 46) (r 47) op why t.regs) := by
  obtain ⟨pc, cur, flags, heap, segment⟩ := s
  obtain ⟨dest, _, seg, ptr, sp, bp, g, l, h⟩ := bad
  dsimp only at dest seg ptr sp bp g l h mapped
  subst pc
  have address (off : Word) : cur 3 + (cur 2 + off) = record btcdAMD64OpcodesBase op + off := by
    rw [← BitVec.add_assoc, ptr]
  cases why <;> dsimp only [errorPC] <;> x86_block mapped <;>
    simp only [sp, zeroAdd, address] <;>
    exact ⟨_, .refl, rfl, seg, rfl, rfl, bp, g, l, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩

open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.Btcd.RiscV (Apart DisjointRead)

/-- Any failed parser read reaches the actual runtime entry with the
corresponding message arguments. The trace starts at the first instruction
of Next and stops before executing runtime code. -/
theorem concat_of_failed_read (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (view : ScriptView m (r 0) data bytes pos)
    (capacity : readLE m (r 0 + 16) 8 = word cap)
    (clear : readLE m (r 0 + 72) 8 = 0)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (link : StackSlot (r 4 - 8) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (spill : StackSlot (frame (r 4) + 120) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (safe : OutsideTables (r 0) 88 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (extra : Apart (frame (r 4) + 120) btcdAMD64NextBase btcdAMD64Next.size)
    (recordSlot : StackSlot (frame (r 4) + 72) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length)
    (recordCode : Apart (frame (r 4) + 72) btcdAMD64NextBase btcdAMD64Next.size)
    (bad : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = none) :
    Arrives ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      ∃ why err, FailedAt m data bytes[pos] pos bytes.length why ∧
      AtError r m fs bytes[pos] why err ∧ Reaches err t ∧
      t.pc = btcdAMD64ConcatString4Base ∧ t.fsBase = fs ∧
      t.mem = store64 err.mem (frame (r 4) - 8) (afterConcat why) ∧
      ConcatArgs err.mem (frame (r 4)) (r 4 - 8) (r 14) (r 46) (r 47) bytes[pos] why t.regs) := by
  obtain ⟨why, reason⟩ := (failed_read view bytes[pos]).mp bad
  obtain ⟨err, path, atErr⟩ := error_of_failed_at r f m fs data bytes pos cap lt bound fits limit
    mapped stack view capacity clear live link spill safe code text extra recordSlot recordCode
    why reason
  have valid : Mapped btcdAMD64NextBase btcdAMD64Next err.mem := by
    have first : Mapped btcdAMD64NextBase btcdAMD64Next (advanced r m) :=
      mapped_store text (by decide) (mapped.afterStore 8 _ code)
    have saved := first.afterStore 8 (r 0) extra
    rw [atErr.2.1]
    cases why
    · exact saved
    · exact saved.afterStore 8 _ recordCode
    · exact saved.afterStore 8 _ recordCode
  obtain ⟨t, tail, args⟩ := enter_concat atErr valid
  exact ⟨t, path.trans tail, why, err, reason, atErr, tail, args⟩

end BtcLean.Impl.ISA.X86.Next
