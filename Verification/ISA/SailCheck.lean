import Tests.AxiomAudit
import LeanRV64D

/-!
  # Comparing decoded RV64 operations with Sail

  Run with the pinned MachCSL model. In user mode the Sail decoder can read
  the four configuration registers below. Any other effect fails the check.
  For 16-bit instructions Sail itself expands the instruction with ExecuteAs.

  Checked claims:
  * At each linear boundary in the fourteen symbols the normalized instruction
    and width agree.
  * On the four linker trampolines the PC and register effects agree at
    both boundaries. The other ten functions still need effect proofs.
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
  | .RTYPEW (b, a, d, .ADDW) => some (.addw (regNo d) (regNo a) (regNo b))
  | .RTYPEW (b, a, d, .SUBW) => some (.subw (regNo d) (regNo a) (regNo b))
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
  | .LOAD (i, a, d, true, 2) => some (.load (regNo d) (regNo a) 2 (i.signExtend 64))
  | .LOAD (i, a, d, false, 4) => some (.lw (regNo d) (regNo a) (i.signExtend 64))
  | .LOAD (i, a, d, false, 8) => some (.load (regNo d) (regNo a) 8 (i.signExtend 64))
  | .LOAD (i, a, d, true, 4) => some (.load (regNo d) (regNo a) 4 (i.signExtend 64))
  | .STORE (i, b, a, 4) => some (.sw (regNo a) (regNo b) (i.signExtend 64))
  | .STORE (i, b, a, 1) => some (.sb (regNo a) (regNo b) (i.signExtend 64))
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

set_option maxRecDepth 16384 in
/-- All 185 instructions in Core GetScriptOp agree with the Sail decoder. -/
theorem getOp_agrees : agrees coreRV64GetOp 0 185 = true := by
  rw [← agreesSuffix_eq (by decide) _ _ (by decide)]
  decide +kernel

set_option maxRecDepth 16384 in
/-- All 86 instructions in Core GetSigOpCount agree with the Sail decoder. -/
theorem sigOps_agrees : agrees coreRV64SigOps 0 86 = true := by
  rw [← agreesSuffix_eq (by decide) _ _ (by decide)]
  decide +kernel

/-- Sail effects for a linker trampoline. The incoming x31 is unknown.
Only a previous write in this trace makes it available to a read.
All unhandled reads, writes, exceptions and memory events fail. -/
private noncomputable def runJump (pc nextPc : Word) (tmp : Option Word) :
    SailM ExecutionResult → Option (Word × Option Word)
  | .pure (.Retire_Success _) => some (nextPc, tmp)
  | .impure (.ok (.regRead .PC)) k => runJump pc nextPc tmp (k pc)
  | .impure (.ok (.regRead .nextPC)) k => runJump pc nextPc tmp (k nextPc)
  | .impure (.ok (.regRead .x31)) k =>
    match tmp with
    | some x => runJump pc nextPc tmp (k x)
    | none => none
  | .impure (.ok (.regRead r)) k =>
    match config r with
    | some x => runJump pc nextPc tmp (k x)
    | none => none
  | .impure (.ok (.regWrite .x31 v)) k => runJump pc nextPc (some v) (k ⟨⟩)
  | .impure (.ok (.regWrite .nextPC v)) k => runJump pc v tmp (k ⟨⟩)
  | _ => none

private noncomputable def jumpStep (code : Array (BitVec 8)) (off : Nat)
    (pc : Word) (tmp : Option Word) : Option (Word × Option Word) := do
  let lo ← code[off]?
  let hi ← code[off + 1]?
  let a ← code[off + 2]?
  let b ← code[off + 3]?
  guard (!LeanRV64D.Functions.isRVC (hi ++ lo))
  let op ← readOnly (ext_decode (b ++ a ++ hi ++ lo))
  runJump pc (pc + 4) tmp (LeanRV64D.Functions.execute op)

private noncomputable def jump (base : Word) (code : Array (BitVec 8)) :
    Option (Word × Word) := do
  let (mid, some scratch) ← jumpStep code 0 base none | none
  guard (mid = base + 4)
  let (dst, some out) ← jumpStep code 4 mid (some scratch) | none
  guard (out = scratch)
  return (scratch, dst)

/-- Both steps retire in Sail, with no effect outside x31 and nextPC.
The memory-fetching replay produces the same PC, complete register file
and memory at both boundaries, for any initial registers. -/
def JumpAgrees (base : Word) (code : Array (BitVec 8)) (dst : Word) : Prop :=
  ∃ scratch, jump base code = some (scratch, dst) ∧
    ∀ (r : Nat → Word) (m : Memory), Text.Mapped base code m →
      let mid := put r 31 scratch
      step ⟨base, r, m⟩ = some ⟨base + 4, mid, m⟩ ∧
      step ⟨base + 4, mid, m⟩ = some ⟨dst, mid, m⟩

private def targets (base : Word) (code : Array (BitVec 8)) : Option (Word × Word) := do
  let (.auipc 31 upper, 4) ← decodeAt code 0 | none
  let (.jalr 0 31 lower, 4) ← decodeAt code 4 | none
  let scratch := base + upper
  return (scratch, (scratch + lower) &&& ~~~1)

private theorem simulate {base dst : Word} {code : Array (BitVec 8)}
    (fits : code.size ≤ 2 ^ 64)
    (effect : jump base code = targets base code)
    (target : (targets base code).map Prod.snd = some dst) :
    JumpAgrees base code dst := by
  obtain ⟨⟨scratch, d⟩, expr, rfl⟩ := Option.map_eq_some_iff.mp target
  rw [JumpAgrees, effect]
  refine ⟨scratch, expr, ?_⟩
  intro r m mapped
  simp only [targets, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at expr
  obtain ⟨a, first, rest⟩ := expr
  split at rest <;> try contradiction
  obtain ⟨b, second, eq⟩ := Option.bind_eq_some_iff.mp rest
  split at eq <;> try contradiction
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  have one := step_of_decodeAt mapped fits first r
  rw [show base + BitVec.ofNat 64 0 = base from BitVec.add_zero _] at one
  exact ⟨one, step_of_decodeAt mapped fits second _⟩

set_option maxRecDepth 8192 in
/-- Both linked gcWriteBarrier2 trampoline steps agree with Sail. -/
theorem gcWriteBarrier2_effects :
    JumpAgrees btcdRV64GCWriteBarrier2TrampolineBase btcdRV64GCWriteBarrier2Trampoline
      btcdRV64GCWriteBarrier2Base := by
  apply simulate (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
/-- Both linked gcWriteBarrier3 trampoline steps agree with Sail. -/
theorem gcWriteBarrier3_effects :
    JumpAgrees btcdRV64GCWriteBarrier3TrampolineBase btcdRV64GCWriteBarrier3Trampoline
      btcdRV64GCWriteBarrier3Base := by
  apply simulate (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
/-- Both linked concatstring4 trampoline steps agree with Sail. -/
theorem concatstring4_effects :
    JumpAgrees btcdRV64ConcatString4TrampolineBase btcdRV64ConcatString4Trampoline
      btcdRV64ConcatString4Base := by
  apply simulate (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
/-- Both linked convT trampoline steps agree with Sail. -/
theorem convT_effects :
    JumpAgrees btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline
      btcdRV64ConvTBase := by
  apply simulate (by decide) (by decide +kernel) (by decide +kernel)

/-- The two instruction boundaries in each trampoline agree with the
Sail decoder independently of the execution comparison. -/
theorem trampolines_agree :
    agrees btcdRV64GCWriteBarrier2Trampoline 0 2 = true ∧
    agrees btcdRV64GCWriteBarrier3Trampoline 0 2 = true ∧
    agrees btcdRV64ConcatString4Trampoline 0 2 = true ∧
    agrees btcdRV64ConvTTrampoline 0 2 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- Both entry stubs, the complete reservation helper and the flush
wrapper decode to the same operations and lengths as in Sail. -/
theorem barrier_agrees :
    agrees btcdRV64GCWriteBarrier2 0 2 = true ∧
    agrees btcdRV64GCWriteBarrier3 0 2 = true ∧
    agrees btcdRV64GCWriteBarrier 0 72 = true ∧
    agrees btcdRV64WBFlushABI 0 1 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← agreesSuffix_eq (by decide) _ _ (by decide)] <;> decide +kernel

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.barrier_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.trampolines_agree
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.gcWriteBarrier2_effects
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.gcWriteBarrier3_effects
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.concatstring4_effects
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.convT_effects

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.scan_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.next_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.getOp_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.sigOps_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.btcd_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.core_agrees

end BtcLean.Impl.ISA.RV64.SailCheck
