import BtcLean.Impl.ISA.RV64.NextDirectAccess
import BtcLean.Impl.ISA.RV64.NextFieldAccess
import BtcLean.Impl.ISA.RV64.Concat

/-!
  # Checked RV64 rejection branches for a truncated push

  The linked code distinguishes a short direct push, a short length
  field and an invalid payload length. Each branch forms arguments
  from the opcode name and the corresponding fixed strings.

  Checked claims:
  * Each failed framing condition reaches its linked error block.
  * From any failed read the checked path reaches runtime.concatstring4
    through its trampoline, before any external return is needed.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {r : Nat → Word} {m : Memory} {data : Word} {bytes : List UInt8}
  {pos cap : Nat} {lt : pos < bytes.length} {op : UInt8} {why : PushFailure}

/-- Every failed framing condition at a live cursor gives a checked
path to the corresponding error block before any runtime call. -/
theorem checked_error (h : PushAccess p r m data bytes pos cap lt)
    (bad : FailedAt m data bytes[pos] pos bytes.length why) :
    CheckedArrives p ⟨btcdRV64NextBase, r, m⟩ (AtError r m bytes[pos] why) := by
  cases why with
  | direct =>
    obtain ⟨lo, small, short⟩ := bad
    obtain ⟨t, path, dest, mem, ptr, _, _, _, _, stack, _, g⟩ := checked_direct_bounds h lo small
    rw [ite_eq_right (Nat.not_le.mpr short)] at dest
    exact ⟨t, path, dest, mem, ptr, stack, g⟩
  | header =>
    obtain ⟨k, pref, short⟩ := bad
    obtain ⟨t, path, dest, mem, ptr, _, _, _, _, _, _, _, _, stack, _, g⟩ := checked_header h pref
    rw [ite_eq_right (Nat.not_le.mpr short)] at dest
    exact ⟨t, path, dest, mem, ptr, stack, g⟩
  | payload =>
    obtain ⟨k, pref, full, short⟩ := bad
    obtain ⟨⟨pc, mid, heap⟩, loads, dest, mem, ptr, _, remain, _, _, _, field, stack, _, g⟩ :=
      checked_length h pref full
    dsimp only at dest mem ptr remain field stack g
    change heap = spilled r m at mem
    change mid 21 = word (payloadLen (spilled r m) data pos k) at field
    subst pc heap
    have image : Text.Mapped btcdRV64NextBase btcdRV64Next (spilled r m) :=
      CheckedTrace.mapped loads h.mapped h.entry.text.2
    rw [payloadLen_eq h.input.view h.after.view full] at field
    have bound := h.bound
    obtain ⟨t, run, branch, memory, keep⟩ := checked_payload_bounds mid _ field remain
      ((read_prefixed h.input.view pref).1 full) (by omega) h.entry.text image
    rw [ite_eq_right (Nat.not_le.mpr short)] at branch
    exact ⟨t, loads.trans run, branch, memory, (keep 5 (by decide) (by decide)).trans ptr,
      (keep 2 (by decide) (by decide)).trans stack, (keep 27 (by decide) (by decide)).trans g⟩

private theorem enterConcat {s : State} (bad : AtError r m op why s)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next s.mem)
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (name : DataAccess p.readable (record btcdRV64OpcodesBase op + 8) 8)
    (len : DataAccess p.readable (record btcdRV64OpcodesBase op + 16) 8)
    (jump : Text.Mapped btcdRV64ConcatString4TrampolineBase
      btcdRV64ConcatString4Trampoline s.mem)
    (jumpEx : TextAccess p btcdRV64ConcatString4TrampolineBase
      btcdRV64ConcatString4Trampoline.size) :
    CheckedArrives p s (fun t => t.pc = btcdRV64ConcatString4Base ∧ t.mem = s.mem ∧
      ConcatArgs s.mem (frame (r 2)) (r 27) op why t.regs) := by
  obtain ⟨pc, cur, heap⟩ := s
  obtain ⟨dest, _, ptr, sp, g⟩ := bad
  dsimp only at dest ptr sp g mapped jump
  subst pc
  cases why <;> dsimp only [errorPC] <;> rv_block mapped <;> rw [ptr] <;>
    refine ⟨len, name, ?_⟩ <;>
    change CheckedArrives p ⟨btcdRV64ConcatString4TrampolineBase, _, _⟩ _ <;>
    rv_block jump <;>
    exact ⟨_, .refl, rfl, rfl, rfl, sp, g, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A failed independent read reaches the linked string helper with
the corresponding message arguments and the original receiver spilled. -/
theorem checked_concat (h : PushAccess p r m data bytes pos cap lt)
    (bad : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = none)
    (name : DataAccess p.readable (record btcdRV64OpcodesBase bytes[pos] + 8) 8)
    (len : DataAccess p.readable (record btcdRV64OpcodesBase bytes[pos] + 16) 8)
    (jump : Text.Mapped btcdRV64ConcatString4TrampolineBase btcdRV64ConcatString4Trampoline m)
    (jumpEx : TextAccess p btcdRV64ConcatString4TrampolineBase
      btcdRV64ConcatString4Trampoline.size) :
    ∃ why, FailedAt m data bytes[pos] pos bytes.length why ∧
      CheckedArrives p ⟨btcdRV64NextBase, r, m⟩ (fun t => t.pc = btcdRV64ConcatString4Base ∧
        t.mem = spilled r m ∧ ConcatArgs t.mem (frame (r 2)) (r 27) bytes[pos] why t.regs) := by
  obtain ⟨why, reason⟩ := (failed_read h.input.view bytes[pos]).mp bad
  obtain ⟨s, path, error⟩ := checked_error h reason
  obtain ⟨t, run, dest, mem, args⟩ := enterConcat error
    (CheckedTrace.mapped path h.mapped h.entry.text.2) h.entry.text name len
    (CheckedTrace.mapped path jump jumpEx.2) jumpEx
  exact ⟨why, reason, t, path.trans run, dest, mem.trans error.2.1, by rwa [mem]⟩

end BtcLean.Impl.ISA.RV64.Next
