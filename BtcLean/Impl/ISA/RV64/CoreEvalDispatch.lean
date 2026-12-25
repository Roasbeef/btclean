import BtcLean.Impl.ISA.Dispatch
import BtcLean.Impl.ISA.RV64.CoreEvalClassify
import BtcLean.Impl.ISA.RV64.CoreEvalTarget

/-!
  # The jump to the handler of an opcode on RV64

  Opcodes from 79 on are looked up in a table of offsets.

  Checked claims:
  * Each counted opcode that is not disabled reaches its handler without
    any change to memory, if the current branch runs.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp : Word} {r : Nat → Word} {op count : Nat}

/-- The opcodes that Core disables. -/
def disabledOps : List Nat :=
  [126, 127, 128, 129, 131, 132, 133, 134, 141, 142, 149, 150, 151, 152, 153]

/-- The distance to the first disabled opcode. -/
private def distance (op : Nat) : Word :=
  BitVec.signExtend 64 (BitVec.truncate 32 (word op + 18446744073709551490#64))

/-- The distance is small between the first and the last of them. -/
private theorem distance_small : ∀ op < 154, 126 ≤ op → ¬27 < (distance op).toNat := by
  decide +kernel

/-- It is large for the other counted opcodes. -/
private theorem distance_large : ∀ op < 256, 96 < op → ¬(126 ≤ op ∧ op ≤ 153) →
    27 < (distance op).toNat := by
  decide +kernel

/-- The bit of the mask is set for the enabled opcodes in this range. -/
private theorem mask_bit : ∀ op < 154, 126 ≤ op → op ∉ disabledOps →
    ((18446744073449405968#64 : Word).sshiftRight (distance op &&& 63#64).toNat &&& 1#64 == 0#64) =
      false := by
  decide +kernel

/-- The number of an entry of the table. -/
private theorem entry_word (big : 96 < op) (byte : op < 256) :
    BitVec.signExtend 64 (BitVec.truncate 32 (word op + 18446744073709551537#64)) =
      word (op - 79) := by
  obtain ⟨i, rfl⟩ : ∃ i, op = i + 79 := ⟨op - 79, by omega⟩
  rw [← X86.Counts.add, BitVec.add_assoc, show word 79 + 18446744073709551537#64 = 0#64 from rfl,
    BitVec.add_zero, X86.Counts.signed (by omega), Nat.add_sub_cancel]

/-- Its offset in the table. -/
private theorem entry_place (byte : op < 256) :
    word op <<< 32 >>> 30 = BitVec.ofNat 64 (4 * op) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, X86.Counts.value (by omega),
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- Every handler starts at an even address. -/
private theorem target_even : ∀ i < 108, (evalEntry + BitVec.ofNat 64 (handlerPlace (79 + i))) &&&
    ~~~1#64 = evalEntry + BitVec.ofNat 64 (handlerPlace (79 + i)) := by
  decide +kernel

/-- An entry of the table can be read, and it leads to the handler. -/
private theorem entry_read (big : 96 < op) (byte : op ≤ 186)
    (table : Mapped coreRV64EvalDispatchBase coreRV64EvalDispatch m)
    (read : Span p.readable coreRV64EvalDispatchBase 432) :
    DataAccess p.readable (BitVec.ofNat 64 (4 * (op - 79)) + (Piece.loop.base + 3563688#64)) 4 ∧
      (((readLE m (BitVec.ofNat 64 (4 * (op - 79)) + (Piece.loop.base + 3563688#64)) 4).truncate
        32).signExtend 64 + (Piece.loop.base + 3563688#64)) &&& ~~~1#64 =
        evalEntry + BitVec.ofNat 64 (handlerPlace op) := by
  obtain ⟨i, rfl⟩ : ∃ i, op = 79 + i := ⟨op - 79, by omega⟩
  rw [show 79 + i - 79 = i by omega,
    show Piece.loop.base + 3563688#64 = coreRV64EvalDispatchBase by decide, BitVec.add_comm
      (BitVec.ofNat 64 (4 * i)), dispatch_offset table (by decide +kernel)
        (show 4 * i + 4 ≤ 432 by omega)]
  refine ⟨⟨?_, read.field (4 * i) 4 (by omega)⟩, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show coreRV64EvalDispatchBase.toNat = 10154468 from rfl]
    omega
  · have := target_table i (by omega)
    rw [tableOffset] at this
    rw [this, target_even i (by omega)]

/-- From the sign extension of the opcode through the table. -/
private theorem tableJump (linked : Linked p m)
    (table : Mapped coreRV64EvalDispatchBase coreRV64EvalDispatch m)
    (read : Span p.readable coreRV64EvalDispatchBase 432) (code : r 11 = word op)
    (big : 96 < op) (byte : op ≤ 186) (sign : r 12 = word op) (one : r 8 = 1)
    {q : Nat → Word} (same : ∀ j ∈ evalKept, r j = q j) :
    CheckedArrives p ⟨evalEntry + 1322, r, m⟩ (fun t =>
      t.pc = evalEntry + BitVec.ofNat 64 (handlerPlace op) ∧ (∀ j ∈ evalKept, t.regs j = q j) ∧
      t.regs 11 = word op ∧ t.regs 12 = word op ∧ t.regs 8 = 1 ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1322 = Piece.loop.base + 1086 by decide]
  rv_steps 2 linked ex linked [code, entry_word big (by omega),
    X86.Counts.signed (n := op - 79) (by omega),
    X86.Counts.value (n := op - 79) (by omega), show ¬107 < op - 79 by omega,
    entry_place (op := op - 79) (by omega)]
  obtain ⟨access, place⟩ := entry_read big byte table read
  exact ⟨access, _, .refl, place, fun j mem => Eq.trans (by
    revert j
    simp [evalKept, put_apply]) (same j mem), code, sign, one, rfl⟩

/-- The counted opcode jumps to its handler. -/
theorem tokenNamed (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (table : Mapped coreRV64EvalDispatchBase coreRV64EvalDispatch m)
    (read : Span p.readable coreRV64EvalDispatchBase 432)
    (top : r 2 = sp) (code : r 11 = word op) (big : 96 < op) (byte : op ≤ 186)
    (enabled : op ∉ disabledOps) (other : op ≠ 171) (one : r 8 = 1)
    (counted : r 14 = word count) (few : count ≤ 201)
    (closed : r 24 = 18446744073709551615#64)
    (mask : readLE m (sp + 64#64) 8 = 18446744073449405968#64) :
    CheckedArrives p ⟨evalEntry + 734, r, m⟩ (fun t =>
      t.pc = evalEntry + BitVec.ofNat 64 (handlerPlace op) ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧
      t.regs 11 = word op ∧ t.regs 12 = word op ∧ t.regs 8 = 1 ∧ t.mem = m) := by
  have whole := linked
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 734 = Piece.loop.base + 498 by decide]
  have fold : BitVec.signExtend 64 (BitVec.truncate 32 (word op + 18446744073709551490#64)) =
    distance op := rfl
  by_cases listed : 126 ≤ op ∧ op ≤ 153
  · rv_steps 4 linked ex room [top, code, counted, closed,
      signedUpTo (n := count) (k := 201) (by omega) (by decide), few, fold,
      distance_small op (by omega) listed.1, mask, mask_bit op (by omega) listed.1 enabled,
      bne, beq_self_eq_true] 1086
    rv_steps 1 linked ex room [code, X86.Counts.signed (n := op) (by omega)] 1086
    rw [show Piece.loop.base + 1086#64 = evalEntry + 1322 by decide]
    exact tableJump whole table read (by exact code) big byte (by rfl) (by exact one)
      (by simp [evalKept, put_apply])
  · have not171 : (word op == 171#64) = false := by
      rw [show (171#64 : Word) = word 171 from rfl, X86.Counts.same (by omega) (by decide)]
      simpa using other
    rv_steps 4 linked ex room [top, code, counted, closed,
      signedUpTo (n := count) (k := 201) (by omega) (by decide), few, fold,
      distance_large op (by omega) big listed, not171,
      bne, beq_self_eq_true] 1086
    refine enterPiece .high 0 whole (by decide) fun code2 ex2 => ?_
    simp only [Piece.image] at code2 ex2
    rv_steps 2 code2 ex2 room [code, closed, bne, beq_self_eq_true,
      X86.Counts.signed (n := op) (by omega)]
    refine enterPiece .loop 598 whole (by decide) fun code3 ex3 => ?_
    simp only [Piece.image] at code3 ex3
    rv_steps 2 code3 ex3 room [signedNonneg (n := op) (by omega),
      signedOver (n := op) (k := 78) (by omega) (by decide), show 78 < op by omega] 1086
    rw [show Piece.loop.base + 1086#64 = evalEntry + 1322 by decide]
    exact tableJump whole table read (by exact code) big byte (by rfl) (by exact one)
      (by simp [evalKept, put_apply])

end BtcLean.Impl.ISA.RV64.CoreEval
