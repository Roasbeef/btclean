import Tests.AxiomAudit
import LeanRV64D

/-!
  # Comparing decoded RV64 operations with Sail

  Run with the pinned MachCSL model. In user mode the Sail decoder can read
  the four configuration registers below. Any other effect fails the check.
  For 16-bit instructions Sail itself expands the instruction with ExecuteAs.

  Checked claims:
  * At each linear instruction boundary in all four symbols, the normalized
    instruction and width agree. Execution effects are a separate obligation.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.ISA.TokenizerImages
open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BtcLean.Impl.Btcd.RiscV BtcLean.Impl.ISA.FinalityImages

private def config : (r : Register) → Option (RegisterType r)
  | .misa => some 0x800000000014112D#64
  | .cur_privilege => some Privilege.User
  | .menvcfg => some 0xA000000000000000#64
  | .senvcfg => some 0#64
  | _ => none

private noncomputable def readOnly {α : Type} : SailM α → Option α
  | .pure x => some x
  | .impure (.ok (.regRead r)) k =>
    match config r with
    | some x => readOnly (k x)
    | none => none
  | _ => none

private def regNo : regidx → Nat
  | .Regidx r => r.toNat

private def normalize : instruction → Option Instruction
  | .ITYPE (i, a, d, .ADDI) => some (.addi (regNo d) (regNo a) (i.signExtend 64))
  | .ITYPE (i, a, d, .ANDI) => some (.andi (regNo d) (regNo a) (i.signExtend 64))
  | .ADDIW (i, a, d) => some (.addiw (regNo d) (regNo a) (i.signExtend 64))
  | .UTYPE (i, d, .LUI) => some (.lui (regNo d) ((i ++ 0#12).signExtend 64))
  | .UTYPE (i, d, .AUIPC) => some (.auipc (regNo d) ((i ++ 0#12).signExtend 64))
  | .RTYPE (b, a, d, .ADD) => some (.add (regNo d) (regNo a) (regNo b))
  | .RTYPE (b, a, d, .SUB) => some (.sub (regNo d) (regNo a) (regNo b))
  | .RTYPE (b, a, d, .OR) => some (.bor (regNo d) (regNo a) (regNo b))
  | .RTYPE (b, a, d, .AND) => some (.band (regNo d) (regNo a) (regNo b))
  | .RTYPE (b, a, d, .XOR) => some (.bxor (regNo d) (regNo a) (regNo b))
  | .SHIFTIOP (n, a, d, .SLLI) => some (.slli (regNo d) (regNo a) n.toNat)
  | .SHIFTIOP (n, a, d, .SRLI) => some (.srli (regNo d) (regNo a) n.toNat)
  | .SHIFTIOP (n, a, d, .SRAI) => some (.srai (regNo d) (regNo a) n.toNat)
  | .LOAD (i, a, d, false, 1) => some (.lb (regNo d) (regNo a) (i.signExtend 64))
  | .LOAD (i, a, d, true, 1) => some (.load (regNo d) (regNo a) 1 (i.signExtend 64))
  | .LOAD (i, a, d, false, 4) => some (.lw (regNo d) (regNo a) (i.signExtend 64))
  | .LOAD (i, a, d, false, 8) => some (.load (regNo d) (regNo a) 8 (i.signExtend 64))
  | .LOAD (i, a, d, true, 4) => some (.load (regNo d) (regNo a) 4 (i.signExtend 64))
  | .STORE (i, b, a, 4) => some (.sw (regNo a) (regNo b) (i.signExtend 64))
  | .STORE (i, b, a, 8) => some (.sd (regNo a) (regNo b) (i.signExtend 64))
  | .BTYPE (i, b, a, op) =>
    let branch := match op with
      | .BEQ => Instruction.beq
      | .BNE => Instruction.bne
      | .BLT => Instruction.blt
      | .BGE => Instruction.bge
      | .BLTU => Instruction.bltu
      | .BGEU => Instruction.bgeu
    some (branch (regNo a) (regNo b) (i.signExtend 64))
  | .JAL (i, d) => some (.jal (regNo d) (i.signExtend 64))
  | .JALR (i, a, d) => some (.jalr (regNo d) (regNo a) (i.signExtend 64))
  | _ => none

private noncomputable def compressed (word : BitVec 16) : Option Instruction := do
  let op ← readOnly (ext_decode_compressed word)
  match ← readOnly (LeanRV64D.Functions.execute op) with
  | .ExecuteAs expanded => normalize expanded
  | .Retire_Success _ =>
    match op with
    | .C_NOP _ => some (.addi 0 0 0)
    | _ => none
  | _ => none

/-- Decode the parcels with Sail, including the expansion of compressed instructions. -/
noncomputable def sailAt (code : Array (BitVec 8)) (off : Nat) : Option (Instruction × Nat) := do
  let lo ← code[off]?
  let hi ← code[off+1]?
  let half := hi ++ lo
  if LeanRV64D.Functions.isRVC half then return (← compressed half, 2)
  let a ← code[off+2]?
  let b ← code[off+3]?
  let op ← readOnly (ext_decode (b ++ a ++ half))
  return (← normalize op, 4)

/-- A complete scan compares operations and byte widths at every boundary.
Any unsupported operation or truncated instruction fails the scan. -/
noncomputable def agrees (code : Array (BitVec 8)) (off : Nat) : Nat → Bool
  | 0 => decide (off = code.size)
  | k + 1 =>
    match decodeAt code off with
    | none => false
    | some (op, n) =>
      decide (sailAt code off = some (op, n)) && agrees code (off + n) k

private theorem sailAt_window (code : Array (BitVec 8)) (off : Nat) :
    sailAt (window code off) 0 = sailAt code off := by
  have get (i : Nat) (hi : i < 4) : (window code off)[i]? = code[off + i]? := by
    simp [window, hi]
  unfold sailAt
  rw [get 0 (by decide), get 1 (by decide), get 2 (by decide), get 3 (by decide)]
  rfl

private noncomputable def agreesSuffix (bs : List (BitVec 8)) : Nat → Bool
  | 0 => bs.isEmpty
  | k + 1 =>
    let chunk := (bs.take 4).toArray
    match decodeAt chunk 0 with
    | none => false
    | some (op, n) =>
      decide (sailAt chunk 0 = some (op, n)) && agreesSuffix (bs.drop n) k

private theorem agreesSuffix_eq {code : Array (BitVec 8)} (fits : code.size ≤ 2 ^ 64)
    (off fuel : Nat) (h : off ≤ code.size) :
    agreesSuffix (code.toList.drop off) fuel = agrees code off fuel := by
  induction fuel generalizing off with
  | zero =>
    apply Bool.eq_iff_iff.mpr
    rw [agreesSuffix, agrees, List.isEmpty_iff, List.drop_eq_nil_iff, Array.length_toList,
      decide_eq_true_eq]
    omega
  | succ k ih =>
    rw [agreesSuffix, agrees]
    change (match decodeAt (window code off) 0 with
      | none => false
      | some (op, n) => decide (sailAt (window code off) 0 = some (op, n)) &&
        agreesSuffix ((code.toList.drop off).drop n) k) = _
    rw [decode_window fits, sailAt_window]
    cases dec : decodeAt code off with
    | none => rfl
    | some pair =>
      obtain ⟨op, n⟩ := pair
      simp only [List.drop_drop, ih _ (decodeAt_bounds dec).2]

set_option maxRecDepth 8192 in
/-- All 50 btcd finality instructions decode to the same operations as Sail. -/
theorem btcd_agrees : agrees btcdRV64 0 50 = true := by decide +kernel

set_option maxRecDepth 8192 in
/-- All 41 Core finality instructions decode to the same operations as Sail. -/
theorem core_agrees : agrees coreRV64 0 41 = true := by decide +kernel

set_option maxRecDepth 16384 in
/-- All 52 scanner instructions agree with the Sail decoder. -/
theorem scan_agrees : agrees btcdRV64Scan 0 52 = true := by
  rw [← agreesSuffix_eq (by decide) _ _ (by decide)]
  decide +kernel

set_option maxRecDepth 16384 in
/-- All 336 instructions in Next agree with the Sail decoder. -/
theorem next_agrees : agrees btcdRV64Next 0 336 = true := by
  rw [← agreesSuffix_eq (by decide) _ _ (by decide)]
  decide +kernel

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.scan_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.next_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.btcd_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.core_agrees

end BtcLean.Impl.ISA.RV64.SailCheck
