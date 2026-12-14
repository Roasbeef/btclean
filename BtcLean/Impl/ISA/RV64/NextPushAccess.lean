import BtcLean.Impl.ISA.RV64.NextOneAccess
import BtcLean.Impl.ISA.Push

/-!
  # Checked entry to the RV64 push paths

  Both push paths save the receiver in the caller's spill area, then
  load the original slice capacity and test the signed record width.
  The receiver spill lies 112 bytes above the nested link.

  Checked claims:
  * The linked lookup and spill reach the branch selected by the live
    width, with the original cursor, length, capacity and data pointer.
  * Both spills preserve the script, tables, barrier flag and saved PC.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

/-- The live script and permissions needed for a push at the given cursor.
The barrier is off and the Go slice has a representable capacity. -/
structure PushAccess (p : Permissions) (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos cap : Nat) (lt : pos < bytes.length) : Prop where
  /-- The signed tokenizer cursor can represent the script length. -/
  bound : bytes.length < 2 ^ 31
  /-- The script fits in the slice. -/
  fits : bytes.length ≤ cap
  /-- Go can represent the capacity as a signed integer. -/
  limit : cap < 2 ^ 63
  /-- The entry, frame and receiver are accessible. -/
  entry : EntryAccess p r
  /-- The script and the width selected by its current byte are readable. -/
  lookup : LookupAccess p data bytes.length bytes[pos]
  /-- The new cursor and slice may be published to this receiver. -/
  write : Span p.writable (r 10) 88
  /-- The caller reserves space for the receiver spill. -/
  save : DataAccess p.writable (frame (r 2) + 112) 8
  /-- Both flag tests can read the barrier word. -/
  barrier : DataAccess p.readable btcdRV64Barrier 4
  /-- The linked function is present at its fixed address. -/
  mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m
  /-- The guard admits this call without growing the stack. -/
  stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat
  /-- The return address is even. -/
  aligned : r 1 &&& ~~~1 = r 1
  /-- The script, receiver and initialized opcode tables agree. -/
  input : Input m (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
    btcdRV64Barrier bytes pos cap
  /-- The link slot misses the receiver and live input. -/
  link : StackSlot (frame (r 2)) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
    btcdRV64SuccessBase btcdRV64Barrier bytes.length
  /-- The receiver spill misses the receiver and live input. -/
  spill : StackSlot (frame (r 2) + 112) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
    btcdRV64SuccessBase btcdRV64Barrier bytes.length
  /-- The receiver misses script and table data. -/
  safe : OutsideTables (r 10) 88 data bytes.length
    btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The receiver misses the barrier word. -/
  flag : DisjointRead (r 10) 88 btcdRV64Barrier 4
  /-- The link spill cannot change linked instructions. -/
  code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size
  /-- The receiver cannot change linked instructions. -/
  text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size

/-- The receiver spill follows the entry link spill and ordinal increment. -/
def spilled (r : Nat → Word) (m : Memory) : Memory :=
  store64 (advanced r m) (frame (r 2) + 112) (r 10)

variable {p : Permissions} {r : Nat → Word} {m : Memory} {data : Word} {bytes : List UInt8}
  {pos cap : Nat} {lt : pos < bytes.length}

/-- The original receiver header and live inputs survive all three writes. -/
theorem PushAccess.after (h : PushAccess p r m data bytes pos cap lt) :
    Input (spilled r m) (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap := by
  unfold spilled advanced
  exact (h.input.advanced h.link h.safe h.flag _ _).spill h.spill _

/-- After both spills the saved link still points back to the caller. -/
theorem PushAccess.saved (h : PushAccess p r m data bytes pos cap lt) :
    readLE (spilled r m) (frame (r 2)) 8 = r 1 := by
  have apart : Apart (frame (r 2) + 112) (frame (r 2) + 0#64) 8 :=
    DisjointRead.atOffsets _ (by decide)
  rw [BitVec.add_zero] at apart
  have keep := h.link.1.flip.storeField 32 4 (by decide)
  exact (apart.read_store _ _).trans ((keep.read_store _ _).trans (readLE_store64 ..))

/-- Prepending a checked trace preserves the destination predicate. -/
theorem arrivesAfter {s t : State} {post : State → Prop}
    (path : CheckedTrace p s t) (tail : CheckedArrives p t post) :
    CheckedArrives p s post := by
  obtain ⟨u, run, done⟩ := tail
  exact ⟨u, path.trans run, done⟩

/-- Lookup and the capacity load reach the direct or prefixed branch
with the selected record and the original script slice in registers. -/
theorem PushAccess.branch (h : PushAccess p r m data bytes pos cap lt)
    (ne : OpcodeTable.width bytes[pos] ≠ 1) :
    CheckedArrives p ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = (if (OpcodeTable.width bytes[pos]).toInt ≤ (1 : Word).toInt then
        btcdRV64NextBase + 476 else btcdRV64NextBase + 210) ∧
      t.mem = spilled r m ∧ t.regs 5 = record btcdRV64OpcodesBase bytes[pos] ∧
      t.regs 6 = word pos ∧ t.regs 7 = word bytes.length ∧ t.regs 9 = word pos ∧
      t.regs 18 = data ∧ t.regs 19 = OpcodeTable.width bytes[pos] ∧ t.regs 20 = word cap ∧
      t.regs 2 = frame (r 2) ∧ t.regs 10 = r 10 ∧ t.regs 27 = r 27) := by
  have active := active_of_index h.input.view lt h.bound h.input.clear
  apply checked_of_lookup r m _ h.mapped h.stack h.code h.link.1 h.entry
    (fun _ => Spend.rvSlot h.write h.entry.aligned (by decide) (by decide) (by decide))
    (fun stop => (active stop).elim)
  intro _ cur top receiver thread
  have mapped : Text.Mapped btcdRV64NextBase btcdRV64Next (advanced r m) :=
    mapped_store h.text (by decide) (h.mapped.afterStore 8 (r 1) h.code)
  have now : Input (advanced r m) (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes pos cap :=
    h.input.advanced h.link h.safe h.flag _ _
  have ex := h.entry.text
  have bound := h.bound
  obtain ⟨⟨pc, regs, heap⟩, path, whereAt, mem, ptr, index, len, idx, base, width, sp, tok, g⟩ :=
    checked_width cur _ data bytes pos lt (by omega) ex (by rw [receiver]; exact h.entry.read)
      (by rw [receiver]; exact h.entry.aligned) h.lookup mapped
      (by rw [receiver]; exact now.view) now.live
  dsimp only at whereAt mem ptr index len idx base width sp tok g
  rw [ite_eq_right ne] at whereAt
  subst pc heap
  rw [top] at sp
  rw [receiver] at tok
  have saved : Text.Mapped btcdRV64NextBase btcdRV64Next (spilled r m) :=
    fun i hi => (h.save.2.store_outside (p.protectedCode _ (ex.2.2 i hi)) _ _).trans (mapped i hi)
  apply arrivesAfter path
  rv_block mapped
  rw [sp, tok]
  refine ⟨h.save, ?_⟩
  rv_block saved
  rw [tok, h.after.capacity, width]
  refine ⟨Spend.rvSlot h.entry.read h.entry.aligned (by decide) (by decide) (by decide),
    _, .refl, ?_, rfl, ptr, index, len, idx, base, width, rfl, sp, tok, g.trans thread⟩
  simp only [decide_eq_true_eq]
  split <;> rfl

end BtcLean.Impl.ISA.RV64.Next
