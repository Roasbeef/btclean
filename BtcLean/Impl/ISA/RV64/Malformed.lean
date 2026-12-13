import BtcLean.Impl.ISA.RV64.Direct
import BtcLean.Impl.ISA.RV64.Field
import BtcLean.Impl.ISA.PushFailure

/-!
  # Malformed RV64 pushes at a live cursor

  The error path must follow the linked bounds checks before relying
  on any runtime contract. The Go write barrier can be on or off.

  Checked claims:
  * Every failed framing condition reaches the corresponding error block
    with the receiver spill and opcode record available.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- The branch that starts constructing the malformed-push error. -/
def errorPC : PushFailure → Word
  | .direct => btcdRV64NextBase + 350
  | .header => btcdRV64NextBase + 988
  | .payload => btcdRV64NextBase + 670

/-- The error block sees the selected opcode record, the saved receiver
and the original caller frame. -/
def AtError (r : Nat → Word) (m : Memory) (op : UInt8) (why : PushFailure)
    (t : State) : Prop :=
  t.pc = errorPC why ∧ t.mem = store64 (advanced r m) (frame (r 2) + 112) (r 10) ∧
  t.regs 5 = record btcdRV64OpcodesBase op ∧ t.regs 2 = frame (r 2) ∧ t.regs 27 = r 27

/-- Every failed framing condition reaches the matching linked error
block from Next entry before any error allocation or barrier test. -/
theorem error_of_failed_at (r : Nat → Word) (m : Memory) (data : Word)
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
    (why : PushFailure) (bad : FailedAt m data bytes[pos] pos bytes.length why) :
    Arrives ⟨btcdRV64NextBase, r, m⟩ (AtError r m bytes[pos] why) := by
  have active := active_of_index view lt bound clear
  apply arrives_of_lookup r m _ mapped stack code link.1 (fun h => (active h).elim)
  intro _ cur sp tok g
  have first : Text.Mapped btcdRV64NextBase btcdRV64Next (advanced r m) :=
    mapped_store text (by decide) (mapped.afterStore 8 (r 1) code)
  have vals : ScriptView (advanced r m) (r 10) data bytes pos ∧
      LiveTables (advanced r m) btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase :=
    after_advance view live link.1 link.2.1 safe _ _
  obtain ⟨t, path, width⟩ := lookup_selects_width cur _ data bytes pos lt
    (by omega) first (by rw [tok]; exact vals.1) vals.2
  have room : readLE (advanced r m) (cur 10 + 16) 8 = word cap := by
    have safeCap : Apart (frame (r 2)) (r 10 + 16) 8 := link.1.field 16 8 (by decide)
    rw [tok, advanced, read_advanced safeCap (DisjointRead.atOffsets _ (by decide)), capacity]
  have check : ∀ k, Prefix bytes[pos] k → Arrives t
      (AtPrefix cur (advanced r m) data pos bytes.length cap k bytes[pos]) := by
    intro k p
    exact prefix_bounds width p lt cap fits limit room first (by rw [sp]; exact extra)
      (by rw [sp, tok]; exact spill.1)
  cases why with
  | direct =>
    obtain ⟨lo, small, short⟩ := bad
    obtain ⟨out, run, branch⟩ := direct_bounds width lo small lt cap fits limit room first
      (by rw [sp]; exact extra) (by rw [sp, tok]; exact spill.1)
    unfold AtDirect at branch
    simp only [sp, tok, g, ite_eq_right (Nat.not_le.mpr short)] at branch
    obtain ⟨pc, mem, ptr, _, _, _, _, _, stack', _, saved⟩ := branch
    exact ⟨out, path.trans run, pc, mem, ptr, stack', saved⟩
  | header =>
    obtain ⟨k, p, short⟩ := bad
    obtain ⟨out, run, branch⟩ := check k p
    unfold AtPrefix at branch
    simp only [sp, tok, g, ite_eq_right (Nat.not_le.mpr short)] at branch
    obtain ⟨pc, mem, ptr, _, _, _, _, _, _, _, _, stack', _, saved⟩ := branch
    exact ⟨out, path.trans run, pc, mem, ptr, stack', saved⟩
  | payload =>
    obtain ⟨k, p, full, short⟩ := bad
    obtain ⟨head, checked, branch⟩ := check k p
    let heap := store64 (advanced r m) (frame (r 2) + 112) (r 10)
    have image : Text.Mapped btcdRV64NextBase btcdRV64Next heap := first.afterStore 8 _ extra
    have keep : Apart (frame (r 2) + 112) (r 10) 32 := fun i hi => spill.1 i (by omega)
    have after : ScriptView heap (r 10) data bytes pos := view_after vals.1 keep spill.2.1.1 _
    obtain ⟨⟨pc, mid, out⟩, loads, length⟩ := load_length branch p lt fits limit full
      (by rw [branch.2.1, sp, tok]; exact image)
    unfold AtLength at length
    simp only [sp, tok, g] at length
    obtain ⟨rfl, rfl, ptr, _, remain, _, _, _, field, stack', _, saved⟩ := length
    rw [payloadLen_eq view after full] at field
    obtain ⟨last, steps, dest, mem, same⟩ :=
      payload_bounds mid heap field remain ((read_prefixed view p).1 full) (by omega) image
    rw [ite_eq_right (Nat.not_le.mpr short)] at dest
    refine ⟨last, path.trans (checked.trans (loads.trans steps)), dest, mem, ?_, ?_, ?_⟩
    · exact (same 5 (by decide) (by decide)).trans ptr
    · exact (same 2 (by decide) (by decide)).trans stack'
    · exact (same 27 (by decide) (by decide)).trans saved

end BtcLean.Impl.ISA.RV64.Next
