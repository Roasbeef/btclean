import BtcLean.Impl.ISA.RV64.Malformed
import BtcLean.Impl.ISA.RV64.Trampoline

/-!
  # The first RV64 runtime call after a malformed push

  All three error blocks concatenate a message from four strings.
  The two outer strings are fixed. A name comes from the selected
  record, and the third string distinguishes the payload check.

  Checked claims:
  * From a failed read at a live cursor, execution reaches concatstring4
    with the correct arguments and return address for the error branch.
  * The trace stops at entry to the runtime. It assumes no runtime result.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- The return address after the error message has been assembled. -/
def afterConcat : PushFailure → Word
  | .direct => btcdRV64NextBase + 396
  | .header => btcdRV64NextBase + 1034
  | .payload => btcdRV64NextBase + 716

/-- The four Go string arguments include the selected opcode name from
the live record. Only a decoded length failure uses the shorter message. -/
def ConcatArgs (m : Memory) (sp g : Word) (op : UInt8) (why : PushFailure)
    (cur : Nat → Word) : Prop :=
  let ptr := record btcdRV64OpcodesBase op
  cur 1 = afterConcat why ∧ cur 2 = sp ∧ cur 27 = g ∧ cur 10 = 0 ∧
  cur 11 = 0x587f45 ∧ cur 12 = 7 ∧
  cur 13 = readLE m (ptr + 8) 8 ∧ cur 14 = readLE m (ptr + 16) 8 ∧
  cur 15 = (match why with | .payload => 0x5a5935 | _ => 0x5a7acf) ∧
  cur 16 = (match why with | .payload => 35 | _ => 37) ∧
  cur 17 = 0x58d780 ∧ cur 8 = 13

/-- The linked call and both trampoline instructions enter concatstring4
with all arguments, the saved continuation and the caller's stack intact. -/
theorem enter_concat {r : Nat → Word} {m : Memory} {op : UInt8} {why : PushFailure}
    {s : State} (bad : AtError r m op why s)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next s.mem)
    (jump : Text.Mapped btcdRV64ConcatString4TrampolineBase
      btcdRV64ConcatString4Trampoline s.mem) :
    Arrives s (fun t => t.pc = btcdRV64ConcatString4Base ∧ t.mem = s.mem ∧
      ConcatArgs s.mem (frame (r 2)) (r 27) op why t.regs) := by
  suffices first : Arrives s (fun t => t.pc = btcdRV64ConcatString4TrampolineBase ∧
      t.mem = s.mem ∧ ConcatArgs s.mem (frame (r 2)) (r 27) op why t.regs) by
    obtain ⟨⟨q, args, heap⟩, path, dest, memory, regs⟩ := first
    change q = _ at dest
    change heap = _ at memory
    subst q heap
    obtain ⟨last, tail, pc, mem, keep⟩ := Trampoline.concatstring4 jump args
    refine ⟨last, path.trans tail, pc, mem, ?_⟩
    unfold ConcatArgs
    simp (disch := decide) only [keep]
    exact regs
  obtain ⟨pc, cur, heap⟩ := s
  obtain ⟨dest, _, ptr, sp, g⟩ := bad
  dsimp only at dest ptr sp g mapped
  subst pc
  cases why <;> dsimp only [errorPC] <;> rv_block mapped <;> rw [ptr] <;>
    exact ⟨_, .refl, rfl, rfl, rfl, sp, g, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)

/-- Any failed parser read reaches the actual runtime entry with the
corresponding message arguments. The trace starts at the first instruction
of Next and stops before executing runtime code. -/
theorem concat_of_failed_read (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (view : ScriptView m (r 10) data bytes pos)
    (capacity : readLE m (r 10 + 16) 8 = word cap)
    (clear : readLE m (r 10 + 72) 8 = 0)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (link : StackSlot (frame (r 2)) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (spill : StackSlot (frame (r 2) + 112) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (extra : Apart (frame (r 2) + 112) btcdRV64NextBase btcdRV64Next.size)
    (jump : Text.Mapped btcdRV64ConcatString4TrampolineBase
      btcdRV64ConcatString4Trampoline m)
    (saveJump : Apart (frame (r 2)) btcdRV64ConcatString4TrampolineBase
      btcdRV64ConcatString4Trampoline.size)
    (spillJump : Apart (frame (r 2) + 112) btcdRV64ConcatString4TrampolineBase
      btcdRV64ConcatString4Trampoline.size)
    (objJump : DisjointRead (r 10) 88 btcdRV64ConcatString4TrampolineBase
      btcdRV64ConcatString4Trampoline.size)
    (bad : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = none) :
    Arrives ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      ∃ why err, FailedAt m data bytes[pos] pos bytes.length why ∧
      AtError r m bytes[pos] why err ∧ Reaches err t ∧
      t.pc = btcdRV64ConcatString4Base ∧ t.mem = err.mem ∧
      ConcatArgs err.mem (frame (r 2)) (r 27) bytes[pos] why t.regs) := by
  obtain ⟨why, reason⟩ := (failed_read view bytes[pos]).mp bad
  obtain ⟨err, path, atErr⟩ := error_of_failed_at r m data bytes pos cap lt bound fits limit
    mapped stack view capacity clear live link spill safe code text extra why reason
  have keep {addr : Word} {image : Array (BitVec 8)} (valid : Text.Mapped addr image m)
      (save : Apart (frame (r 2)) addr image.size)
      (obj : DisjointRead (r 10) 88 addr image.size)
      (slot : Apart (frame (r 2) + 112) addr image.size) : Text.Mapped addr image err.mem := by
    rw [atErr.2.1]
    have first : Text.Mapped addr image (advanced r m) :=
      mapped_store obj (by decide) (valid.afterStore 8 _ save)
    exact first.afterStore 8 _ slot
  obtain ⟨t, tail, args⟩ := enter_concat atErr (keep mapped code text extra)
    (keep jump saveJump objJump spillJump)
  exact ⟨t, path.trans tail, why, err, reason, atErr, tail, args⟩

end BtcLean.Impl.ISA.RV64.Next
