import BtcLean.Impl.ISA.X86.NextDirectAccess
import BtcLean.Impl.ISA.X86.NextPrefixAccess
import BtcLean.Impl.ISA.X86.Concat

/-!
  # Checked x86-64 rejection branches for malformed pushes

  The linked error blocks select the right strings for a short direct
  push, a truncated length field or a length exceeding the remaining
  bytes. Each loads the selected opcode name from the table.

  Checked claims:
  * A failed read reaches its matching error block.
  * The linked CALL enters concatstring4 with the actual message
    arguments and pushes the matching continuation address.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Apart DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 16384

variable {p : Permissions} {r : Nat → Word} {m : Memory} {fs data : Word}
  {bytes : List UInt8} {pos cap : Nat} {lt : pos < bytes.length}
  {op : UInt8} {why : PushFailure}

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- A failed framing test at the represented cursor reaches the
corresponding linked error block before any runtime call. -/
theorem checked_error (h : PushAccess p r m data bytes pos cap lt)
    (f : Flags) (fs : Word) (bad : FailedAt m data bytes[pos] pos bytes.length why) :
    CheckedArrives p ⟨btcdAMD64NextBase, r, f, m, fs⟩ (AtError r m fs bytes[pos] why) := by
  have active := active_of_index h.input.view lt h.bound h.input.clear
  apply checked_of_lookup r f m fs _ h.mapped h.stack h.code h.link.1 h.entry
    (fun _ => Spend.xSlot h.write (by decide)) (fun stop => (active stop).elim)
  intro _ cur flags sp bp tok g low high
  have first : Mapped btcdAMD64NextBase btcdAMD64Next (advanced r m) :=
    mapped_store h.text (by decide) (h.mapped.afterStore 8 (r 5) h.code)
  have now : Input (advanced r m) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes pos cap :=
    h.input.advanced h.link h.safe h.flag _ _
  have bound := h.bound
  have read : UserSpan p.readable (cur 0) 88 := by rw [tok]; exact h.entry.read
  obtain ⟨user, t, path, width⟩ := checked_width cur flags _ fs data bytes pos lt
    (by omega) h.entry.text read h.lookup first (by rw [tok]; exact now.view) now.live
  have room : readLE (advanced r m) (cur 0 + 16) 8 = word cap := by
    rw [tok]
    exact now.capacity
  have check : ∀ k, Prefix bytes[pos] k → CheckedArrives p t
      (AtPrefix cur (advanced r m) fs data pos bytes.length cap k bytes[pos]) := by
    intro k pref
    exact checkedPrefixBounds width pref lt cap h.fits h.limit h.entry.text
      (by rw [sp]; exact h.save) (by rw [sp]; exact h.recordRW.1) read room first
      (by rw [sp]; exact h.extra) (by rw [sp]; exact h.recordCode)
      (by rw [sp, tok]; exact h.spill.1)
  cases why with
  | direct =>
    obtain ⟨lo, small, short⟩ := bad
    obtain ⟨_, out, run, branch⟩ := checkedDirectBounds width lo small lt cap
      h.fits h.limit h.entry.text (by rw [sp]; exact h.save) read room first
      (by rw [sp]; exact h.extra) (by rw [sp, tok]; exact h.spill.1)
    unfold AtDirect at branch
    simp only [sp, bp, tok, g, low, high, ite_eq_right (Nat.not_le.mpr short)] at branch
    obtain ⟨pc, mem, seg, _, _, _, _, _, _, _, table, off, stack', rbp, _, saved, l, h⟩ := branch
    exact ⟨user, out, path.trans run, pc, mem, seg, by rw [off, table, BitVec.add_comm]; rfl,
      stack', rbp, saved, l, h⟩
  | header =>
    obtain ⟨k, p, short⟩ := bad
    obtain ⟨_, out, run, branch⟩ := check k p
    unfold AtPrefix at branch
    simp only [sp, bp, tok, g, low, high, ite_eq_right (Nat.not_le.mpr short)] at branch
    obtain ⟨pc, mem, seg, _, _, _, _, _, _, _, _, _, _, table, off, stack', rbp, _, saved,
      l, h⟩ := branch
    exact ⟨user, out, path.trans run, pc, mem, seg, by rw [off, table, BitVec.add_comm]; rfl,
      stack', rbp, saved, l, h⟩
  | payload =>
    obtain ⟨k, p, full, short⟩ := bad
    obtain ⟨_, head, checked, branch⟩ := check k p
    let one := store64 (advanced r m) (frame (r 4) + 120) (r 0)
    let heap := store64 one (frame (r 4) + 72) (record btcdAMD64OpcodesBase bytes[pos])
    have image : Mapped btcdAMD64NextBase btcdAMD64Next heap :=
      (first.afterStore 8 _ h.extra).afterStore 8 _ h.recordCode
    have after := (now.spill h.spill (r 0)).spill h.recordSlot
      (record btcdAMD64OpcodesBase bytes[pos])
    obtain ⟨_, ⟨pc, mid, cc, out, fs'⟩, loads, length⟩ :=
      checked_length branch p lt h.fits h.limit full h.entry.text h.lookup.2.2.1
      (by rw [branch.2.1, sp, tok]; exact image)
    unfold AtLength at length
    simp only [sp, bp, tok, g, low, high] at length
    obtain ⟨rfl, rfl, seg, _, _, _, remain, _, field, table, off, stack', rbp, _,
      saved, l, hi⟩ := length
    rw [payloadLen_eq h.input.view after.view full] at field
    obtain ⟨_, last, steps, dest, regs, mem, base⟩ :=
      checked_payload mid cc heap fs' field remain ((read_prefixed h.input.view p).1 full)
        (by omega) h.entry.text image
    rw [ite_eq_right (Nat.not_le.mpr short)] at dest
    refine ⟨user, last, path.trans (checked.trans (loads.trans steps)), dest, mem,
      base.trans seg, ?_⟩
    rw [regs]
    exact ⟨by rw [off, table, BitVec.add_comm]; rfl, stack', rbp, saved, l, hi⟩

private theorem enterConcat {s : State} (bad : AtError r m fs op why s)
    (ex : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
    (name : UserSpan p.readable (record btcdAMD64OpcodesBase op + 8) 8)
    (len : UserSpan p.readable (record btcdAMD64OpcodesBase op + 16) 8)
    (save : UserSpan p.writable (frame (r 4) - 8) 8)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next s.mem) :
    CheckedArrives p s (fun t => t.pc = btcdAMD64ConcatString4Base ∧ t.fsBase = fs ∧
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
    exact ⟨len, name, save, by dsimp only; decide, _, .refl, rfl, seg,
       rfl, rfl, bp, g, l, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl⟩

/-- A failed independent read reaches the linked runtime entry
with the branch-specific message and checked link store. -/
theorem checked_concat (h : PushAccess p r m data bytes pos cap lt)
    (f : Flags) (fs : Word)
    (name : UserSpan p.readable (record btcdAMD64OpcodesBase bytes[pos] + 8) 8)
    (len : UserSpan p.readable (record btcdAMD64OpcodesBase bytes[pos] + 16) 8)
    (save : UserSpan p.writable (frame (r 4) - 8) 8)
    (bad : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = none) :
    ∃ why err, FailedAt m data bytes[pos] pos bytes.length why ∧
      CheckedTrace p ⟨btcdAMD64NextBase, r, f, m, fs⟩ err ∧
      AtError r m fs bytes[pos] why err ∧
      CheckedArrives p err (fun t =>
        t.pc = btcdAMD64ConcatString4Base ∧ t.fsBase = fs ∧
        t.mem = store64 err.mem (frame (r 4) - 8) (afterConcat why) ∧
        ConcatArgs err.mem (frame (r 4)) (r 4 - 8) (r 14) (r 46) (r 47) bytes[pos] why t.regs) := by
  obtain ⟨why, reason⟩ := (failed_read h.input.view bytes[pos]).mp bad
  obtain ⟨_, err, path, atErr⟩ := checked_error h f fs reason
  refine ⟨why, err, reason, path, atErr, enterConcat atErr h.entry.text name len save ?_⟩
  intro i hi
  exact (path.frame (p.protectedCode _ (h.entry.text.2 i hi).2)).trans (h.mapped i hi)

end BtcLean.Impl.ISA.X86.Next
