import BtcLean.Impl.ISA.CoreNumberTables
import BtcLean.Impl.ISA.Dispatch
import BtcLean.Impl.ISA.RV64.CoreEvalDispatch
import BtcLean.Impl.ISA.RV64.CoreEvalSlice

/-!
  # The jump tables of the arithmetic opcodes on RV64

  The handler of the unary opcodes and the handler of the binary opcodes read
  the opcode from the frame and jump through a table of their own.

  Checked claims:
  * `unaryJump` and `binaryJump`: each opcode reaches the listed place. Only
    X13, X14 and X15 change.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

private def unaryRaw := isa_region coreRV64EvalScript 1590 40
private def binaryRaw := isa_region coreRV64EvalScript 6740 40

private def unaryCode := unaryRaw.val
private def binaryCode := binaryRaw.val

private def unarySlice : Slice := ⟨1590, unaryCode, by decide +kernel, _, by decide +kernel,
  unaryRaw.property⟩
private def binarySlice : Slice := ⟨6740, binaryCode, by decide +kernel, _, by decide +kernel,
  binaryRaw.property⟩

variable {p : Permissions} {m : Memory} {sp : Word} {r : Nat → Word} {op : Nat}

/-- The code of the unary operation with the byte `op`. -/
def unaryPlace (op : Nat) : Nat :=
  [5356, 5454, 5548, 5548, 5432, 5530, 5334, 5230].getD (op - 0x8b) 0

/-- The code of the binary operation with the byte `op`. -/
def binaryPlace (op : Nat) : Nat :=
  [7060, 7216, 7024, 7024, 7024, 7024, 7024, 7196, 7080, 6780, 6780, 7182, 7172, 7162, 7142, 7122,
    7110, 7068].getD (op - 0x93) 0

/-- The number of an entry of the first table. -/
private theorem unaryEntry : ∀ op < 256, 0x8b ≤ op → op ≤ 0x92 → BitVec.signExtend 64
    (BitVec.truncate 32 (word op + 18446744073709551477#64)) = word (op - 0x8b) := by
  decide +kernel

/-- The number of an entry of the second table. -/
private theorem binaryEntry : ∀ op < 256, 0x93 ≤ op → op ≤ 0xa4 → BitVec.signExtend 64
    (BitVec.truncate 32 (word op + 18446744073709551469#64)) = word (op - 0x93) := by
  decide +kernel

/-- The offset of an entry in its table. -/
private theorem shifted_entry : ∀ n < 256, word n <<< 32 >>> 30 = BitVec.ofNat 64 (4 * n) := by
  decide +kernel

/-- The entry `i` of the two tables in the pinned bytes. -/
private abbrev entry (i : Nat) : Word :=
  (BitVec.truncate 32 (readLE (Btcd.RiscV.Text.text 0#64 coreRV64NumberDispatch)
    (BitVec.ofNat 64 (4 * i)) 4)).signExtend 64

private theorem unaryEntries : ∀ op < 256, 0x8b ≤ op → op ≤ 0x92 →
    (entry (op - 0x8b) + coreRV64NumberDispatchBase) &&& ~~~1#64 =
      evalEntry + BitVec.ofNat 64 (unaryPlace op) := by decide +kernel

private theorem binaryEntries : ∀ op < 256, 0x93 ≤ op → op ≤ 0xa4 →
    (entry (op - 0x93 + 8) + (coreRV64NumberDispatchBase + 32#64)) &&& ~~~1#64 =
      evalEntry + BitVec.ofNat 64 (binaryPlace op) := by decide +kernel

/-- An entry can be read. -/
private theorem entry_access {i : Nat} (read : Span p.readable coreRV64NumberDispatchBase 104)
    (fit : i < 26) :
    DataAccess p.readable (coreRV64NumberDispatchBase + BitVec.ofNat 64 (4 * i)) 4 := by
  refine ⟨?_, read.field (4 * i) 4 (by omega)⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    show coreRV64NumberDispatchBase.toNat = 10154900 from rfl]
  omega

/-- The machine has moved to `pc`. Only three registers differ. -/
def Jumped (r : Nat → Word) (m : Memory) (pc : Word) (t : State) : Prop :=
  t.pc = pc ∧ (∀ i, i ≠ 13 → i ≠ 14 → i ≠ 15 → t.regs i = r i) ∧ t.mem = m

/-- The jump of the unary opcodes. -/
theorem unaryJump (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (table : Mapped coreRV64NumberDispatchBase coreRV64NumberDispatch m)
    (read : Span p.readable coreRV64NumberDispatchBase 104)
    (top : r 2 = sp) (code : readLE m (sp + 204#64) 4 = word op)
    (low : 0x8b ≤ op) (high : op ≤ 0x92) :
    CheckedArrives p ⟨evalEntry + 1590, r, m⟩
      (Jumped r m (evalEntry + BitVec.ofNat 64 (unaryPlace op))) := by
  refine enterSlice unarySlice unaryCode 0 linked rfl (by decide) fun code' ex => ?_
  rv_steps 2 code' ex room [top, code, X86.Counts.signed (n := op) (by omega),
    unaryEntry op (by omega) low high, X86.Counts.signed (n := op - 0x8b) (by omega),
    X86.Counts.value (n := op - 0x8b) (by omega), show ¬7 < op - 0x8b by omega,
    shifted_entry (op - 0x8b) (by omega)]
  have reached := unaryEntries op (by omega) low high
  have access := entry_access (i := op - 0x8b) read (by omega)
  rw [show unarySlice.base + 3562766#64 = coreRV64NumberDispatchBase by decide, BitVec.add_comm
    (BitVec.ofNat 64 _), dispatch_offset table (by decide +kernel)
      (by change _ ≤ 104; omega), reached]
  exact ⟨access, _, .refl, rfl, fun i h13 h14 h15 => by simp [put_apply, h13, h14, h15], rfl⟩

/-- The jump of the binary opcodes. -/
theorem binaryJump (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (table : Mapped coreRV64NumberDispatchBase coreRV64NumberDispatch m)
    (read : Span p.readable coreRV64NumberDispatchBase 104)
    (top : r 2 = sp) (code : readLE m (sp + 204#64) 4 = word op)
    (low : 0x93 ≤ op) (high : op ≤ 0xa4) :
    CheckedArrives p ⟨evalEntry + 6740, r, m⟩
      (Jumped r m (evalEntry + BitVec.ofNat 64 (binaryPlace op))) := by
  refine enterSlice binarySlice binaryCode 0 linked rfl (by decide) fun code' ex => ?_
  rv_steps 2 code' ex room [top, code, X86.Counts.signed (n := op) (by omega),
    binaryEntry op (by omega) low high, X86.Counts.signed (n := op - 0x93) (by omega),
    X86.Counts.value (n := op - 0x93) (by omega), show ¬17 < op - 0x93 by omega,
    shifted_entry (op - 0x93) (by omega)]
  have reached := binaryEntries op (by omega) low high
  have access := entry_access (i := op - 0x93 + 8) read (by omega)
  have place : coreRV64NumberDispatchBase + BitVec.ofNat 64 (4 * (op - 0x93 + 8)) =
      BitVec.ofNat 64 (4 * (op - 0x93)) + (coreRV64NumberDispatchBase + 32#64) := by
    rw [Nat.mul_add, BitVec.ofNat_add]
    simp only [BitVec.add_comm, BitVec.add_assoc]
  rw [show binarySlice.base + 3557648#64 = coreRV64NumberDispatchBase + 32#64 by decide, ← place,
    dispatch_offset table (by decide +kernel) (by change _ ≤ 104; omega), reached]
  exact ⟨access, _, .refl, rfl, fun i h13 h14 h15 => by simp [put_apply, h13, h14, h15], rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval
