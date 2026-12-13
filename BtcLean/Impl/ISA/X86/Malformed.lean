import BtcLean.Impl.ISA.X86.Direct
import BtcLean.Impl.ISA.X86.Field
import BtcLean.Impl.ISA.PushFailure

/-!
  # Malformed x86-64 pushes at a live cursor

  The error path must follow the linked bounds checks before relying
  on any runtime contract. The Go write barrier can be on or off.

  Checked claims:
  * Every failed framing condition reaches the corresponding error block
    with the receiver spill and opcode record available.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Apart DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- The branch that starts constructing the malformed-push error. -/
def errorPC : PushFailure → Word
  | .direct => btcdAMD64NextBase + 338
  | .header => btcdAMD64NextBase + 1055
  | .payload => btcdAMD64NextBase + 692

/-- The error block sees the selected opcode record, the saved receiver
and the original caller frame. -/
def AtError (r : Nat → Word) (m : Memory) (fs : Word) (op : UInt8) (why : PushFailure)
    (t : State) : Prop :=
  let saved := store64 (advanced r m) (frame (r 4) + 120) (r 0)
  let heap := match why with
    | .direct => saved
    | _ => store64 saved (frame (r 4) + 72) (record btcdAMD64OpcodesBase op)
  t.pc = errorPC why ∧ t.mem = heap ∧ t.fsBase = fs ∧
  t.regs 3 + t.regs 2 = record btcdAMD64OpcodesBase op ∧
  t.regs 4 = frame (r 4) ∧ t.regs 5 = r 4 - 8 ∧ t.regs 14 = r 14 ∧
  t.regs 46 = r 46 ∧ t.regs 47 = r 47

/-- Every failed framing condition reaches the matching linked error
block from Next entry before any error allocation or barrier test. -/
theorem error_of_failed_at (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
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
    (why : PushFailure) (bad : FailedAt m data bytes[pos] pos bytes.length why) :
    Arrives ⟨btcdAMD64NextBase, r, f, m, fs⟩ (AtError r m fs bytes[pos] why) := by
  have active := active_of_index view lt bound clear
  apply arrives_of_lookup r f m fs _ mapped stack code link.1 (fun h => (active h).elim)
  intro _ cur flags sp bp tok g low high
  have first : Mapped btcdAMD64NextBase btcdAMD64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 5) code)
  have vals : ScriptView (advanced r m) (r 0) data bytes pos ∧
      LiveTables (advanced r m) btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase :=
    after_advance view live link.1 link.2.1 safe _ _
  obtain ⟨t, path, width⟩ := lookup_selects_width cur flags _ fs data bytes pos lt
    (by omega) first (by rw [tok]; exact vals.1) vals.2
  have room : readLE (advanced r m) (cur 0 + 16) 8 = word cap := by
    have safeCap : Apart (r 4 - 8) (r 0 + 16) 8 := link.1.field 16 8 (by decide)
    rw [tok, advanced, read_advanced safeCap (DisjointRead.atOffsets _ (by decide)), capacity]
  have check : ∀ k, Prefix bytes[pos] k → Arrives t
      (AtPrefix cur (advanced r m) fs data pos bytes.length cap k bytes[pos]) := by
    intro k p
    exact prefix_bounds width p lt cap fits limit room first (by rw [sp]; exact extra)
      (by rw [sp]; exact recordCode) (by rw [sp, tok]; exact spill.1)
  cases why with
  | direct =>
    obtain ⟨lo, small, short⟩ := bad
    obtain ⟨out, run, branch⟩ := direct_bounds width lo small lt cap fits limit room first
      (by rw [sp]; exact extra) (by rw [sp, tok]; exact spill.1)
    unfold AtDirect at branch
    simp only [sp, bp, tok, g, low, high, ite_eq_right (Nat.not_le.mpr short)] at branch
    obtain ⟨pc, mem, seg, _, _, _, _, _, _, _, table, off, stack', rbp, _, saved, l, h⟩ := branch
    exact ⟨out, path.trans run, pc, mem, seg, by rw [off, table, BitVec.add_comm]; rfl,
      stack', rbp, saved, l, h⟩
  | header =>
    obtain ⟨k, p, short⟩ := bad
    obtain ⟨out, run, branch⟩ := check k p
    unfold AtPrefix at branch
    simp only [sp, bp, tok, g, low, high, ite_eq_right (Nat.not_le.mpr short)] at branch
    obtain ⟨pc, mem, seg, _, _, _, _, _, _, _, _, _, _, table, off, stack', rbp, _, saved,
      l, h⟩ := branch
    exact ⟨out, path.trans run, pc, mem, seg, by rw [off, table, BitVec.add_comm]; rfl,
      stack', rbp, saved, l, h⟩
  | payload =>
    obtain ⟨k, p, full, short⟩ := bad
    obtain ⟨head, checked, branch⟩ := check k p
    let one := store64 (advanced r m) (frame (r 4) + 120) (r 0)
    let heap := store64 one (frame (r 4) + 72) (record btcdAMD64OpcodesBase bytes[pos])
    have image : Mapped btcdAMD64NextBase btcdAMD64Next heap :=
      (first.afterStore 8 _ extra).afterStore 8 _ recordCode
    have keep : Apart (frame (r 4) + 120) (r 0) 32 := fun i hi => spill.1 i (by omega)
    have keep' : Apart (frame (r 4) + 72) (r 0) 32 := fun i hi => recordSlot.1 i (by omega)
    have after : ScriptView heap (r 0) data bytes pos :=
      view_after (view_after vals.1 keep spill.2.1.1 _) keep' recordSlot.2.1.1 _
    obtain ⟨⟨pc, mid, cc, out, fs'⟩, loads, length⟩ := load_length branch p lt fits limit full
      (by rw [branch.2.1, sp, tok]; exact image)
    unfold AtLength at length
    simp only [sp, bp, tok, g, low, high] at length
    obtain ⟨rfl, rfl, seg, _, _, _, remain, _, field, table, off, stack', rbp, _,
      saved, l, h⟩ := length
    rw [payloadLen_eq view after full] at field
    obtain ⟨last, steps, dest, regs, mem, base⟩ :=
      payload_bounds mid cc heap fs' field remain ((read_prefixed view p).1 full) (by omega) image
    rw [ite_eq_right (Nat.not_le.mpr short)] at dest
    refine ⟨last, path.trans (checked.trans (loads.trans steps)), dest, mem, base.trans seg, ?_⟩
    rw [regs]
    exact ⟨by rw [off, table, BitVec.add_comm]; rfl, stack', rbp, saved, l, h⟩

end BtcLean.Impl.ISA.X86.Next
