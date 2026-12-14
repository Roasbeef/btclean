import BtcLean.Impl.ISA.X86.NextOneAccess
import BtcLean.Impl.ISA.X86.Push
import BtcLean.Impl.ISA.X86.Payload

/-!
  # The checked x86-64 push frame

  A push spills the receiver above the return address. A prefixed push
  also spills its record pointer below the saved frame pointer.

  Checked claims:
  * The stack writes preserve both the return link and saved frame pointer.
  * Every live token reaches its selected width with the ordinal incremented.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Apart DisjointRead
  readLE_store64 read_after_spill)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)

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
  write : UserSpan p.writable (r 0) 88
  /-- The incoming argument slot can hold the receiver. -/
  save : UserSpan p.writable (frame (r 4) + 120) 8
  /-- The selected opcode record can be saved and reloaded. -/
  recordRW : UserSpan p.writable (frame (r 4) + 72) 8 ∧
    UserSpan p.readable (frame (r 4) + 72) 8
  /-- Both flag tests can read the barrier word. -/
  barrier : UserSpan p.readable btcdAMD64Barrier 4
  /-- The linked code is mapped at its fixed address. -/
  mapped : Mapped btcdAMD64NextBase btcdAMD64Next m
  /-- The guard admits the call without growing the stack. -/
  stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat
  /-- The return PC is a user address. -/
  canonical : (readLE m (r 4) 8).toNat < 2 ^ 47
  /-- Receiver writes preserve the return address. -/
  ret : DisjointRead (r 0) 88 (r 4) 8
  /-- The receiver, script and tables represent a live token. -/
  input : Input m (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
    btcdAMD64Barrier bytes pos cap
  /-- The saved frame pointer misses the receiver and input. -/
  link : StackSlot (r 4 - 8) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
    btcdAMD64SuccessBase btcdAMD64Barrier bytes.length
  /-- The receiver spill misses the receiver and input. -/
  spill : StackSlot (frame (r 4) + 120) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
    btcdAMD64SuccessBase btcdAMD64Barrier bytes.length
  /-- The record spill misses the receiver and input. -/
  recordSlot : StackSlot (frame (r 4) + 72) (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
    btcdAMD64SuccessBase btcdAMD64Barrier bytes.length
  /-- The receiver misses the script and tables. -/
  safe : OutsideTables (r 0) 88 data bytes.length
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The receiver misses the barrier word. -/
  flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4
  /-- The saved frame pointer misses the instructions. -/
  code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size
  /-- The receiver misses the instructions. -/
  text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size
  /-- The receiver spill misses the instructions. -/
  extra : Apart (frame (r 4) + 120) btcdAMD64NextBase btcdAMD64Next.size
  /-- The record spill misses the instructions. -/
  recordCode : Apart (frame (r 4) + 72) btcdAMD64NextBase btcdAMD64Next.size
  /-- Go reserves XMM15 for zero stores. -/
  zero : r 46 = 0 ∧ r 47 = 0

variable {p : Permissions} {r : Nat → Word} {m : Memory} {data : Word} {bytes : List UInt8}
  {pos cap : Nat} {lt : pos < bytes.length}

/-- The caller link and saved frame pointer survive the receiver spill. -/
theorem PushAccess.saved (h : PushAccess p r m data bytes pos cap lt) :
    let mem := store64 (advanced r m) (frame (r 4) + 120) (r 0)
    readLE mem (r 4 - 8) 8 = r 5 ∧ readLE mem (r 4) 8 = readLE m (r 4) 8 := by
  have slot : frame (r 4) + 120 = r 4 + 8 := by
    simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have gap : Apart (r 4 + 8) (r 4 + (-8)) 8 := DisjointRead.atOffsets _ (by decide)
  have gap' : Apart (r 4 + 8) (r 4 + 0#64) 8 := DisjointRead.atOffsets _ (by decide)
  have apart : Apart (r 4 + (-8)) (r 4 + 0#64) 8 := DisjointRead.atOffsets _ (by decide)
  rw [BitVec.add_zero] at gap' apart
  rw [BitVec.add_neg_eq_sub] at gap apart
  dsimp only
  rw [slot]
  constructor
  · have keep := h.link.1.flip.storeField 32 4 (by decide)
    exact (gap.read_store _ _).trans ((keep.read_store _ _).trans (readLE_store64 ..))
  · rw [read_after_spill _ _ _ _ _ gap', advanced,
      read_advanced apart (h.ret.storeField 32 4 (by decide))]

/-- A checked return from the selected width also proves a checked
return from the entry of Next. -/
theorem PushAccess.branch (h : PushAccess p r m data bytes pos cap lt)
    (f : Flags) (fs : Word) (post : State → Prop)
    (cont : ∀ (cur : Nat → Word) (t : State), cur 4 = frame (r 4) → cur 5 = r 4 - 8 →
      cur 0 = r 0 → cur 14 = r 14 → cur 46 = r 46 → cur 47 = r 47 →
      AtWidth cur (advanced r m) fs data pos bytes.length bytes[pos] t →
      Returns p t post) :
    Returns p ⟨btcdAMD64NextBase, r, f, m, fs⟩ post := by
  have active := active_of_index h.input.view lt h.bound h.input.clear
  have run : CheckedArrives p ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      ∃ cur, cur 4 = frame (r 4) ∧ cur 5 = r 4 - 8 ∧ cur 0 = r 0 ∧ cur 14 = r 14 ∧
        cur 46 = r 46 ∧ cur 47 = r 47 ∧
        AtWidth cur (advanced r m) fs data pos bytes.length bytes[pos] t) := by
    apply checked_of_lookup r f m fs _ h.mapped h.stack h.code h.link.1 h.entry
      (fun _ => Spend.xSlot h.write (by decide)) (fun stop => (active stop).elim)
    intro _ cur flags sp bp receiver g low high
    have entry : Mapped btcdAMD64NextBase btcdAMD64Next (advanced r m) :=
      mapped_store h.text (by decide) (h.mapped.afterStore 8 (r 5) h.code)
    have now := h.input.advanced h.link h.safe h.flag (r 5) (readLE m (r 0 + 32) 4 + 1)
    have bound := h.bound
    obtain ⟨user, t, path, width⟩ :=
      checked_width cur flags _ fs data bytes pos lt (by omega) h.entry.text
        (by rw [receiver]; exact h.entry.read) h.lookup entry
        (by rw [receiver]; exact now.view) now.live
    exact ⟨user, t, path, cur, sp, bp, receiver, g, low, high, width⟩
  obtain ⟨_, t, path, cur, sp, bp, tok, g, low, high, width⟩ := run
  exact Returns.prepend path (cont cur t sp bp tok g low high width)

end BtcLean.Impl.ISA.X86.Next
