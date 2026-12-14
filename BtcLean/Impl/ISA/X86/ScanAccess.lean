import BtcLean.Impl.ISA.X86.ScanNextAccess

/-!
  # x86-64 scanner access to Next

  Measure slots from the bottom of the shared stack footprint. Each
  Next call pushes its return PC at offset 120. The saved frame pointer,
  opcode record, receiver spill and tokenizer occupy disjoint slots.

  Checked claims:
  * Combined permissions supply the scanner and nested call fields.
  * The pushed link preserves the tokenizer and its live input bytes.
  * The nested push paths access the header, capacity and live tables
    with the required stack space and canonical return PC.
-/

namespace BtcLean.Impl.ISA.X86.Scan

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead Apart readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 16384

/-- The two linked images, accessible stack, guard, script and lookup
tables for a scanner with the runtime write barrier disabled. -/
structure Access (p : Permissions) (sp g data : Word) (bytes : List UInt8) : Prop where
  /-- The scanner is executable. -/
  scan : UserSpan p.executable btcdAMD64ScanBase btcdAMD64Scan.size
  /-- The linked tokenizer is executable. -/
  next : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size
  /-- The scanner and tokenizer may read their stack slots. -/
  read : UserSpan p.readable (bottom sp) 248
  /-- The scanner and tokenizer may write their stack slots. -/
  write : UserSpan p.writable (bottom sp) 248
  /-- Neither frame overlaps the scanner. -/
  scanText : Clear sp btcdAMD64ScanBase btcdAMD64Scan.size
  /-- Neither frame overlaps Next. -/
  code : Clear sp btcdAMD64NextBase btcdAMD64Next.size
  /-- The live script and lookup tables miss both frames. -/
  tables : OutsideTables (bottom sp) 248 data bytes.length
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The guard for both stack checks is readable. -/
  guard : UserSpan p.readable (g + 16) 8
  /-- Neither frame can overwrite the guard. -/
  safe : Clear sp (g + 16) 8
  /-- Next can test the barrier flag. -/
  barrier : UserSpan p.readable btcdAMD64Barrier 4
  /-- Neither frame can overwrite the flag. -/
  flag : Clear sp btcdAMD64Barrier 4
  /-- Each in-range byte permits the tokenizer's lookup. -/
  lookup : ∀ i (hi : i < bytes.length), Next.LookupAccess p data bytes.length bytes[i]
  /-- The scanner may read the selected opcode. -/
  opcode : ∀ op, UserSpan p.readable (record btcdAMD64OpcodesBase op) 1
  /-- The scanner may read the success flag for that opcode. -/
  hit : ∀ op : UInt8, UserSpan p.readable (btcdAMD64SuccessBase + op.toBitVec.zeroExtend 64) 1

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp g data : Word} {bytes : List UInt8} {pos cap : Nat} {permit : Word → Prop}

/-- The OP_SUCCESS scanner has the stack and Next permissions
common to both tokenizer loops. -/
theorem Access.shared (h : Access p sp g data bytes) : NextAccess p sp g data bytes :=
  ⟨h.next, h.read, h.write, h.code, h.tables, h.guard, h.safe, h.barrier, h.flag,
    h.lookup, h.opcode⟩

/-- The scanner's initialized tokenizer is separate from the live script
and lookup tables. -/
theorem Access.outerTables (h : Access p sp g data bytes) :
    OutsideTables sp 120 data bytes.length btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase :=
  h.shared.outerTables

/-- Each of the four modified stack words misses the tokenizer, input
bytes, tables and barrier flag. -/
theorem Access.slot (h : Access p sp g data bytes) (off : Nat)
    (which : off = 80 ∨ off = 112 ∨ off = 120 ∨ off = 128) :
    StackSlot (bottom sp + word off) (sp + 8) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length :=
  h.shared.slot off which

/-- The CALL instruction preserves the represented suffix and receiver. -/
theorem Access.pushed (h : Access p sp g data bytes)
    (input : Input m (sp + 8) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap) :
    Input (store64 m (sp - 8) (btcdAMD64ScanBase + 95)) (sp + 8) data btcdAMD64Slot
      btcdAMD64OpcodesBase btcdAMD64SuccessBase btcdAMD64Barrier bytes pos cap :=
  h.shared.pushed input

/-- Both the stopped and successful cases can enter Next, save RBP
and reload the link and tokenizer header. -/
theorem Access.entry (h : Access p sp g data bytes)
    (top : r 4 = sp - 8) (tok : r 0 = sp + 8) (thread : r 14 = g) :
    Next.EntryAccess p r :=
  h.shared.entry top tok thread

/-- The represented cursor and scanner permissions supply every premise
of the checked token reader at a live script byte. -/
theorem Access.push (h : Access p sp g data bytes)
    (top : r 4 = sp - 8) (tok : r 0 = sp + 8) (thread : r 14 = g)
    (low : r 46 = 0) (high : r 47 = 0)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (room : (readLE m (g + 16) 8).toNat < (sp - 8).toNat)
    (link : readLE m (sp - 8) 8 = btcdAMD64ScanBase + 95)
    (input : Input m (sp + 8) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap) (lt : pos < bytes.length)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63) :
    Next.PushAccess p r m data bytes pos cap lt :=
  h.shared.push top tok thread low high next room (by rw [link]; decide) input lt bound fits limit

end BtcLean.Impl.ISA.X86.Scan
