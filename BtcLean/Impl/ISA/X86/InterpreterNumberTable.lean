import BtcLean.Impl.ISA.CoreNumberImages
import BtcLean.Impl.ISA.Dispatch
import BtcLean.Impl.ISA.X86.InterpreterClassify
import BtcLean.Impl.ISA.X86.InterpreterSlice

/-!
  # The jump tables of the arithmetic opcodes on x86-64

  The handler of the unary opcodes and the handler of the binary opcodes read
  the opcode from the frame and jump through a table of their own.

  Checked claims:
  * `unaryJump` and `binaryJump`: each opcode reaches the listed place. Only
    RAX and RDX change.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

private def unaryRaw := isa_region coreAMD64EvalScript 2527 37
private def binaryRaw := isa_region coreAMD64EvalScript 11992 37

private def unaryCode := unaryRaw.val
private def binaryCode := binaryRaw.val

private def unaryPart : Slice := ⟨2527, unaryCode, _, by decide +kernel, unaryRaw.property⟩
private def binaryPart : Slice := ⟨11992, binaryCode, _, by decide +kernel, binaryRaw.property⟩

/-- The unsigned comparison of `op + d` with `n`, as the code computes it. -/
private abbrev above (d n : Word) (op : Nat) : Bool :=
  !(decide ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (word op)) + d))))).toNat <
        (BitVec.zeroExtend 64 (BitVec.truncate 32 n)).toNat) ||
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (word op)) + d)))) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 n))

private theorem unaryInside : ∀ op < 256, 0x8b ≤ op → op ≤ 0x92 →
    above 18446744073709551477#64 7#64 op = false := by decide +kernel

private theorem binaryInside : ∀ op < 256, 0x93 ≤ op → op ≤ 0xa4 →
    above 18446744073709551469#64 17#64 op = false := by decide +kernel

/-- The index into the table. -/
private abbrev index (d : Word) (op : Nat) : Word :=
  BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (word op)) + d)) <<< 2

private theorem unaryIndex : ∀ op < 256, 0x8b ≤ op → op ≤ 0x92 →
    index 18446744073709551477#64 op = BitVec.ofNat 64 (4 * (op - 0x8b)) := by decide +kernel

private theorem binaryIndex : ∀ op < 256, 0x93 ≤ op → op ≤ 0xa4 →
    32#64 + index 18446744073709551469#64 op = BitVec.ofNat 64 (4 * (op - 0x93 + 8)) := by
  decide +kernel

variable {p : Permissions} {m : Memory} {fs sp : Word} {r : Nat → Word} {f : Flags} {op : Nat}

/-- The code of the unary operation with the byte `0x8b + i`. -/
def unaryPlace (op : Nat) : Nat :=
  [7733, 7865, 7977, 7977, 7824, 7952, 7701, 7545].getD (op - 0x8b) 0

/-- The code of the binary operation with the byte `op`. -/
def binaryPlace (op : Nat) : Nat :=
  [12604, 12585, 12300, 12300, 12300, 12300, 12300, 12561, 12519, 12029, 12029, 12493, 12467,
    12441, 12415, 12388, 12362, 12336].getD (op - 0x93) 0

/-- The entry `i` of the two tables in the pinned bytes. -/
private abbrev entry (i : Nat) : Word :=
  (BitVec.truncate 32 (readLE (Btcd.RiscV.Text.text 0#64 coreAMD64NumberDispatch)
    (BitVec.ofNat 64 (4 * i)) 4)).signExtend 64

private theorem unaryEntries : ∀ op < 256, 0x8b ≤ op → op ≤ 0x92 →
    entry (op - 0x8b) + coreAMD64NumberDispatchBase =
      evalEntry + BitVec.ofNat 64 (unaryPlace op) := by decide +kernel

private theorem binaryEntries : ∀ op < 256, 0x93 ≤ op → op ≤ 0xa4 →
    entry (op - 0x93 + 8) + (coreAMD64NumberDispatchBase + 32#64) =
      evalEntry + BitVec.ofNat 64 (binaryPlace op) := by decide +kernel

private theorem unaryPlaces : ∀ op < 256, 0x8b ≤ op → op ≤ 0x92 →
    (evalEntry + BitVec.ofNat 64 (unaryPlace op)).toNat < 2 ^ 47 := by decide +kernel

private theorem binaryPlaces : ∀ op < 256, 0x93 ≤ op → op ≤ 0xa4 →
    (evalEntry + BitVec.ofNat 64 (binaryPlace op)).toNat < 2 ^ 47 := by decide +kernel

private theorem unaryTable (x : Word) :
    unaryPart.base + (20#64 + (7#64 + (4579086#64 + x))) = coreAMD64NumberDispatchBase + x := by
  have : unaryPart.base + (20#64 + (7#64 + 4579086#64)) = coreAMD64NumberDispatchBase := by decide
  rw [← this]
  simp only [BitVec.add_assoc]

private theorem binaryTable (x : Word) : binaryPart.base + (20#64 + (7#64 + (4569653#64 + x))) =
    coreAMD64NumberDispatchBase + (32#64 + x) := by
  have : binaryPart.base + (20#64 + (7#64 + 4569653#64)) = coreAMD64NumberDispatchBase + 32#64 := by
    decide
  rw [← BitVec.add_assoc coreAMD64NumberDispatchBase, ← this]
  simp only [BitVec.add_assoc]

/-- The machine has moved to `pc`. Only RAX and RDX differ. -/
def Jumped (r : Nat → Word) (m : Memory) (fs pc : Word) (t : State) : Prop :=
  t.pc = pc ∧ t.fsBase = fs ∧ (∀ i, i ≠ 0 → i ≠ 2 → t.regs i = r i) ∧ t.mem = m

/-- The jump of the unary opcodes. -/
theorem unaryJump (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (table : Mapped coreAMD64NumberDispatchBase coreAMD64NumberDispatch m)
    (read : UserSpan p.readable coreAMD64NumberDispatchBase coreAMD64NumberDispatch.size)
    (frame : r 5 = sp + 1840#64) (code : readLE m (sp + 180#64) 4 = word op)
    (low : 0x8b ≤ op) (high : op ≤ 0x92) :
    CheckedArrives p ⟨evalEntry + 2527, r, f, m, fs⟩
      (Jumped r m fs (evalEntry + BitVec.ofNat 64 (unaryPlace op))) := by
  refine enterSlice unaryPart unaryCode 0 linked rfl (by decide) fun code' ex => ?_
  x86_steps 1 code' ex room [frame, code]
  rw [ite_eq_right fun yes => Bool.false_ne_true
    ((unaryInside op (by omega) low high).symm.trans yes)]
  x86_steps 1 code' ex room [frame, code]
  have at_ := unaryIndex op (by omega) low high
  unfold index at at_
  rw [unaryTable, at_, dispatch_offset table (by decide +kernel)
    (by change _ ≤ 104; omega)]
  refine ⟨read.field (4 * (op - 0x8b)) 4 (by change _ ≤ 104; omega), ?_⟩
  have reached := unaryEntries op (by omega) low high
  rw [show unaryPart.base + 4579113#64 = coreAMD64NumberDispatchBase by decide, reached]
  exact ⟨unaryPlaces op (by omega) low high, _, .refl, rfl, rfl,
    fun i h0 h2 => by simp [put_apply, h0, h2], rfl⟩

/-- The jump of the binary opcodes. -/
theorem binaryJump (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (table : Mapped coreAMD64NumberDispatchBase coreAMD64NumberDispatch m)
    (read : UserSpan p.readable coreAMD64NumberDispatchBase coreAMD64NumberDispatch.size)
    (frame : r 5 = sp + 1840#64) (code : readLE m (sp + 180#64) 4 = word op)
    (low : 0x93 ≤ op) (high : op ≤ 0xa4) :
    CheckedArrives p ⟨evalEntry + 11992, r, f, m, fs⟩
      (Jumped r m fs (evalEntry + BitVec.ofNat 64 (binaryPlace op))) := by
  refine enterSlice binaryPart binaryCode 0 linked rfl (by decide) fun code' ex => ?_
  x86_steps 1 code' ex room [frame, code]
  rw [ite_eq_right fun yes => Bool.false_ne_true
    ((binaryInside op (by omega) low high).symm.trans yes)]
  x86_steps 1 code' ex room [frame, code]
  have at_ := binaryIndex op (by omega) low high
  unfold index at at_
  rw [binaryTable, at_, dispatch_offset table (by decide +kernel)
    (by change _ ≤ 104; omega)]
  refine ⟨read.field (4 * (op - 0x93 + 8)) 4 (by change _ ≤ 104; omega), ?_⟩
  have reached := binaryEntries op (by omega) low high
  rw [show binaryPart.base + 4569680#64 = coreAMD64NumberDispatchBase + 32#64 by decide, reached]
  exact ⟨binaryPlaces op (by omega) low high, _, .refl, rfl, rfl,
    fun i h0 h2 => by simp [put_apply, h0, h2], rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
