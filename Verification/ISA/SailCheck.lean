import Tests.AxiomCommand
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.Region
import BtcLean.Impl.ISA.RV64.Window
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.RV64.EvalDispatch
import SailAcquireDecode

/-!
  # Comparing decoded RV64 operations with Sail

  Run with the pinned MachCSL model. In user mode the Sail decoder can read
  the four configuration registers below. Any other effect fails the check.
  For 16-bit instructions Sail itself expands the instruction with ExecuteAs.

  Checked claims:
  * At each linear boundary in the fourteen symbols the normalized instruction
    and width agree.
  * The RV64 signature checker uses a compressed indirect call with a link.
  * Core's growth call includes the compressed ADDW in its five instructions.
  * All fifteen instructions through the ordinary output count call agree,
    including MULW with its sign-extended low word.
  * On the four linker trampolines the PC and register effects agree at
    both boundaries.
  * Every LR.D.AQ register pair has the exact pinned encoding and
    register effect on one hart with an unchanged snapshot of reservable
    RAM. Ordinary RAM rejects the same load at the physical access check.
  * Every register and control operation agrees with Sail for arbitrary
    register contents with a halfword-aligned successor.
  * At each agreed boundary a permission-checked instruction on flat
    ordinary RAM retires in Sail with the same registers, PC and memory.
    This uses the local fetch rule. It does not model a Linux page walk.

  As in MachCSL's URunRW, UExecAluGpr and UExecCtlBase, interpret Sail's
  register requests directly and reduce through the bind rule. Here the
  result identifies the exact state produced by the local executor.
  The data proof follows the checks in MachCSL's UTranslate, UMemRam and
  UMemExec, using a flat mapping and the local byte memory at RAM events.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BtcLean.Impl.Btcd.RiscV BtcLean.Impl.ISA.FinalityImages

private def regNo : regidx → Nat
  | .Regidx r => r.toNat

private def normalize : instruction → Option Instruction
  | .ITYPE (i, a, d, .ADDI) => some (.addi (regNo d) (regNo a) (i.signExtend 64))
  | .ITYPE (i, a, d, .SLTIU) => some (.sltiu (regNo d) (regNo a) (i.signExtend 64))
  | .ITYPE (i, a, d, .XORI) => some (.xori (regNo d) (regNo a) (i.signExtend 64))
  | .ITYPE (i, a, d, .ORI) => some (.ori (regNo d) (regNo a) (i.signExtend 64))
  | .ITYPE (i, a, d, .ANDI) => some (.andi (regNo d) (regNo a) (i.signExtend 64))
  | .ADDIW (i, a, d) => some (.addiw (regNo d) (regNo a) (i.signExtend 64))
  | .RTYPEW (b, a, d, .ADDW) => some (.addw (regNo d) (regNo a) (regNo b))
  | .RTYPEW (b, a, d, .SUBW) => some (.subw (regNo d) (regNo a) (regNo b))
  | .UTYPE (i, d, .LUI) => some (.lui (regNo d) ((i ++ 0#12).signExtend 64))
  | .UTYPE (i, d, .AUIPC) => some (.auipc (regNo d) ((i ++ 0#12).signExtend 64))
  | .FENCE (0b0000, 0b1111, 0b1111, .Regidx 0b00000, .Regidx 0b00000) => some .fence
  | .RTYPE (b, a, d, .SLTU) => some (.sltu (regNo d) (regNo a) (regNo b))
  | .RTYPE (b, a, d, .ADD) => some (.add (regNo d) (regNo a) (regNo b))
  | .RTYPE (b, a, d, .SUB) => some (.sub (regNo d) (regNo a) (regNo b))
  | .RTYPE (b, a, d, .OR) => some (.bor (regNo d) (regNo a) (regNo b))
  | .RTYPE (b, a, d, .AND) => some (.band (regNo d) (regNo a) (regNo b))
  | .RTYPE (b, a, d, .XOR) => some (.bxor (regNo d) (regNo a) (regNo b))
  | .MUL (b, a, d, ⟨.Low, .Signed, .Signed⟩) => some (.mul (regNo d) (regNo a) (regNo b))
  | .MUL (b, a, d, ⟨.High, .Unsigned, .Unsigned⟩) => some (.mulhu (regNo d) (regNo a) (regNo b))
  | .MULW (b, a, d) => some (.mulw (regNo d) (regNo a) (regNo b))
  | .RTYPE (b, a, d, .SLL) => some (.sll (regNo d) (regNo a) (regNo b))
  | .RTYPE (b, a, d, .SRL) => some (.srl (regNo d) (regNo a) (regNo b))
  | .RTYPE (b, a, d, .SRA) => some (.sra (regNo d) (regNo a) (regNo b))
  | .SHIFTIOP (n, a, d, .SLLI) => some (.slli (regNo d) (regNo a) n.toNat)
  | .SHIFTIOP (n, a, d, .SRLI) => some (.srli (regNo d) (regNo a) n.toNat)
  | .SHIFTIOP (n, a, d, .SRAI) => some (.srai (regNo d) (regNo a) n.toNat)
  | .SHIFTIWOP (n, a, d, .SLLIW) => some (.slliw (regNo d) (regNo a) n.toNat)
  | .SHIFTIWOP (n, a, d, .SRLIW) => some (.srliw (regNo d) (regNo a) n.toNat)
  | .SHIFTIWOP (n, a, d, .SRAIW) => some (.sraiw (regNo d) (regNo a) n.toNat)
  | .LOAD (i, a, d, false, 1) => some (.lb (regNo d) (regNo a) (i.signExtend 64))
  | .LOAD (i, a, d, true, 1) => some (.load (regNo d) (regNo a) 1 (i.signExtend 64))
  | .LOAD (i, a, d, true, 2) => some (.load (regNo d) (regNo a) 2 (i.signExtend 64))
  | .LOAD (i, a, d, false, 4) => some (.lw (regNo d) (regNo a) (i.signExtend 64))
  | .LOAD (i, a, d, false, 8) => some (.load (regNo d) (regNo a) 8 (i.signExtend 64))
  | .LOAD (i, a, d, true, 4) => some (.load (regNo d) (regNo a) 4 (i.signExtend 64))
  | .STORE (i, b, a, 4) => some (.sw (regNo a) (regNo b) (i.signExtend 64))
  | .STORE (i, b, a, 2) => some (.sh (regNo a) (regNo b) (i.signExtend 64))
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

/-- A four-byte window gives exactly the original Sail decode at its first byte. -/
theorem sailAt_window (code : Array (BitVec 8)) (off : Nat) :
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
/-- Sail and the local decoder agree on both blocks of the initialized
guard path, including the full fence and the compressed return. -/
theorem guard_agrees :
    agrees (coreRV64GuardAcquire.extract 0 10) 0 3 = true ∧
    agrees (coreRV64GuardAcquire.extract 74 78) 0 2 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- Sail agrees on all three executed instructions in the memset PLT stub. -/
theorem memset_agrees :
    agrees (coreRV64MemsetPLT.extract 0 12) 0 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
/-- Sail agrees on the pair of word shifts that test the serialized sign byte. -/
theorem word_shifts_agree :
    agrees (EvalImages.coreRV64ScriptNum.extract 236 244) 0 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
/-- The fifteen instructions through the output count call agree with
Sail. The multiply at byte 1106 reads x18 and x15 and updates x18. -/
theorem output_count_agrees :
    agrees (region EvalImages.coreRV64SignatureHash 1074 52) 0 15 = true ∧
    sailAt EvalImages.coreRV64SignatureHash 1106 = some (.mulw 18 18 15, 4) := by
  constructor <;> decide +kernel

set_option maxRecDepth 8192 in
/-- The tokenizer control encodes MULW. The linked instruction
with the same registers at offset 62 is SUBW. -/
theorem word_control_agrees :
    sailAt #[0x3b, 0x87, 0xf5, 0x02] 0 = some (.mulw 14 11 15, 4) ∧
    sailAt coreRV64GetOp 62 = some (.subw 14 11 15, 4) := by
  constructor <;> decide +kernel

set_option maxRecDepth 16384 in
/-- Sail agrees on the ten instructions from the second encoding
return through the indirect call to the transaction checker. -/
theorem checker_dispatch_agrees :
    agrees (region EvalImages.coreRV64EvalCheckSig 508 22) 0 10 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- Sail agrees on the five instructions computing the signature
capacity and calling the growth helper, including the compressed ADDW. -/
theorem signature_growth_agrees :
    agrees (region EvalImages.coreRV64BuildSignatureScript 474 16) 0 5 = true := by
  decide +kernel

set_option maxRecDepth 65536 in
/-- Sail matches the mask setup, disabled-opcode test and both blocks
of the active selector from the linked RV64 interpreter. -/
theorem eval_dispatch_agrees :
    agrees (region EvalImages.coreRV64EvalScript 342 30) 0 13 = true ∧
    agrees (region EvalImages.coreRV64EvalScript 432 28) 0 9 = true ∧
    agrees (region Eval.dispatch 4 40) 0 12 = true := by
  decide +kernel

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

private def ofState (pc : Word) (s : State) : (r : Register) → Option (RegisterType r)
  | .PC => some pc
  | .nextPC => some s.pc
  | .x1 => some (s.regs 1)
  | .x2 => some (s.regs 2)
  | .x3 => some (s.regs 3)
  | .x4 => some (s.regs 4)
  | .x5 => some (s.regs 5)
  | .x6 => some (s.regs 6)
  | .x7 => some (s.regs 7)
  | .x8 => some (s.regs 8)
  | .x9 => some (s.regs 9)
  | .x10 => some (s.regs 10)
  | .x11 => some (s.regs 11)
  | .x12 => some (s.regs 12)
  | .x13 => some (s.regs 13)
  | .x14 => some (s.regs 14)
  | .x15 => some (s.regs 15)
  | .x16 => some (s.regs 16)
  | .x17 => some (s.regs 17)
  | .x18 => some (s.regs 18)
  | .x19 => some (s.regs 19)
  | .x20 => some (s.regs 20)
  | .x21 => some (s.regs 21)
  | .x22 => some (s.regs 22)
  | .x23 => some (s.regs 23)
  | .x24 => some (s.regs 24)
  | .x25 => some (s.regs 25)
  | .x26 => some (s.regs 26)
  | .x27 => some (s.regs 27)
  | .x28 => some (s.regs 28)
  | .x29 => some (s.regs 29)
  | .x30 => some (s.regs 30)
  | .x31 => some (s.regs 31)
  | _ => none

private def observe (pc : Word) (s : State) (r : Register) : Option (RegisterType r) :=
  match config r with
  | some v => some v
  | none => ofState pc s r

private def update (s : State) : (r : Register) → RegisterType r → Option State
  | .nextPC, v => some { s with pc := v }
  | .x1, v => some { s with regs := put s.regs 1 v }
  | .x2, v => some { s with regs := put s.regs 2 v }
  | .x3, v => some { s with regs := put s.regs 3 v }
  | .x4, v => some { s with regs := put s.regs 4 v }
  | .x5, v => some { s with regs := put s.regs 5 v }
  | .x6, v => some { s with regs := put s.regs 6 v }
  | .x7, v => some { s with regs := put s.regs 7 v }
  | .x8, v => some { s with regs := put s.regs 8 v }
  | .x9, v => some { s with regs := put s.regs 9 v }
  | .x10, v => some { s with regs := put s.regs 10 v }
  | .x11, v => some { s with regs := put s.regs 11 v }
  | .x12, v => some { s with regs := put s.regs 12 v }
  | .x13, v => some { s with regs := put s.regs 13 v }
  | .x14, v => some { s with regs := put s.regs 14 v }
  | .x15, v => some { s with regs := put s.regs 15 v }
  | .x16, v => some { s with regs := put s.regs 16 v }
  | .x17, v => some { s with regs := put s.regs 17 v }
  | .x18, v => some { s with regs := put s.regs 18 v }
  | .x19, v => some { s with regs := put s.regs 19 v }
  | .x20, v => some { s with regs := put s.regs 20 v }
  | .x21, v => some { s with regs := put s.regs 21 v }
  | .x22, v => some { s with regs := put s.regs 22 v }
  | .x23, v => some { s with regs := put s.regs 23 v }
  | .x24, v => some { s with regs := put s.regs 24 v }
  | .x25, v => some { s with regs := put s.regs 25 v }
  | .x26, v => some { s with regs := put s.regs 26 v }
  | .x27, v => some { s with regs := put s.regs 27 v }
  | .x28, v => some { s with regs := put s.regs 28 v }
  | .x29, v => some { s with regs := put s.regs 29 v }
  | .x30, v => some { s with regs := put s.regs 30 v }
  | .x31, v => some { s with regs := put s.regs 31 v }
  | _, _ => none

/-! ## The flat user-mode platform

The register-only walk rejects memory effects. The data walk also
interprets the platform registers, reads and writes. Both share the
same PC, integer register file and user-mode decoder configuration.
The first NAPOT entry allows the low 56 bits of address space. The
permission proof excludes the interrupt controller and address wrap. -/

private def ramProfile (policy : Reservability) : PMA_Region :=
  { base := 0
    size := 0x100000000000000
    include_in_device_tree := true
    attributes := {
      mem_type := .MainMemory
      cacheable := true
      coherent := true
      executable := true
      readable := true
      writable := true
      read_idempotent := true
      write_idempotent := true
      misaligned_exceptions := ⟨none, none, .AlignmentException⟩
      atomic_support := .AMONone
      reservability := policy
      supports_cbo_zero := false
      supports_pte_read := true
      supports_pte_write := true
      misaligned_atomicity_granule_size_exp := 0
      vector_misaligned_atomicity_granule_size_exp := 0 } }

private def ramConfig : BitVec 8 := 0x1f

private def ramAddress : Word := 0x1fffffffffffff

private def ramConfigs : Vector (BitVec 8) 64 :=
  (Vector.replicate 64 0).set 0 ramConfig

private def ramAddresses : Vector Word 64 :=
  (Vector.replicate 64 0).set 0 ramAddress

/-- Writing the first unlocked protection entry preserves both its NAPOT
address and its read, write and execute permissions in the Sail model. -/
theorem ram_programmable :
    pmpWriteAddr false false 0 ramAddress = ramAddress ∧
    pmpWriteCfg 0 ramConfig = pure ramConfig ∧
    ramAddresses[0] = ramAddress ∧ ramConfigs[0] = ramConfig := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private def platform (policy : Reservability) : (r : Register) → Option (RegisterType r)
  | .mstatus => some 0xA00000000#64
  | .satp => some 0#64
  | .pma_regions => some [ramProfile policy]
  | .pmpcfg_n => some ramConfigs
  | .pmpaddr_n => some ramAddresses
  | .htif_tohost_base => some none
  | _ => none

private def observeWith (policy : Reservability) (memory : Bool)
    (pc : Word) (s : State) (r : Register) :
    Option (RegisterType r) :=
  match observe pc s r with
  | some v => some v
  | none => if memory then platform policy r else none

private noncomputable def interpret {α : Type} (policy : Reservability) (memory : Bool)
    (pc : Word) (s : State) :
    SailM α → Option (α × State)
  | .pure x => some (x, s)
  | .impure (.ok (.regRead r)) k =>
    match observeWith policy memory pc s r with
    | some x => interpret policy memory pc s (k x)
    | none => none
  | .impure (.ok (.regWrite r x)) k =>
    match update s r x with
    | some t => interpret policy memory pc t (k ⟨⟩)
    | none => none
  -- In a single-threaded execution on ordinary RAM the full barrier has no data effect.
  | .impure (.ok (.barrier .Barrier_RISCV_rw_rw)) k => interpret policy memory pc s (k ())
  | .impure (.ok (.memRead n _ req)) k =>
    if memory then
      interpret policy memory pc s (k (.Ok ((readLE s.mem req.pa n).truncate (8 * n), none)))
    else none
  | .impure (.ok (.memWrite n _ req)) k =>
    if !memory then none else
      match req.value with
      | none => none
      | some v =>
        let t := { s with mem := storeLE n s.mem req.pa (v.zeroExtend 64) }
        interpret policy memory pc t (k (.Ok (some true)))
  | _ => none

private theorem walk_pure {policy : Reservability} {α : Type} (memory : Bool)
    (pc : Word) (s : State) (x : α) :
    interpret policy memory pc s (pure x) = some (x, s) := rfl

private theorem walk_bind {policy : Reservability} {α β : Type} (memory : Bool)
    (pc : Word) (s : State) (m : SailM α)
    (k : α → SailM β) :
    interpret policy memory pc s (m >>= k) =
      (interpret policy memory pc s m).bind (fun u => interpret policy memory pc u.2 (k u.1)) := by
  induction m generalizing s with
  | pure x => rfl
  | impure request cont ih =>
    cases request with
    | error => rfl
    | ok effect =>
      change interpret policy memory pc s (.impure (.ok effect) (fun x => cont x >>= k)) = _
      cases effect
      case barrier b => cases b <;> first | rfl | exact ih () s
      all_goals
        simp only [interpret]
        repeat' split
        all_goals simp only [ih, Option.bind]

private theorem cases5 (i : BitVec 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
    i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨
    i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
    i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨
    i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by
  revert i
  decide +kernel

private theorem walk_read {policy : Reservability} (memory : Bool)
    (pc : Word) (s : State) (a : regidx) :
    interpret policy memory pc s (rX_bits a) = some (reg s.regs (regNo a), s) := by
  cases a with
  | Regidx i =>
    rcases cases5 i with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem walk_write {policy : Reservability} (memory : Bool)
    (pc : Word) (s : State) (d : regidx) (v : Word) :
    interpret policy memory pc s (wX_bits d v)
    = some ((), { s with regs := put s.regs (regNo d) v }) := by
  cases d with
  | Regidx i =>
    rcases cases5 i with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

local notation "walk" => interpret Reservability.RsrvNone false
local notation "ramWalk" => interpret Reservability.RsrvNone true

private theorem enable_ram {α : Type} {pc : Word} {s t : State} {m : SailM α} {x : α}
    (h : walk pc s m = some (x, t)) : ramWalk pc s m = some (x, t) := by
  induction m generalizing s with
  | pure => exact h
  | impure event k ih =>
    cases event with
    | error => contradiction
    | ok op =>
      cases op <;> try contradiction
      case regRead r =>
        simp only [interpret, observeWith] at h ⊢
        cases eq : observe pc s r with
        | none => rw [eq] at h; contradiction
        | some v =>
          rw [eq] at h
          exact ih v h
      case barrier b =>
        cases b <;> first | contradiction | exact ih () h
      case regWrite r v =>
        simp only [interpret] at h ⊢
        cases eq : update s r v with
        | none => rw [eq] at h; contradiction
        | some u =>
          rw [eq] at h
          exact ih () h

/-- The two operations retire with the same state at any instruction width. -/
def Effects (op : instruction) (localOp : Instruction) : Prop :=
  ∀ (n : Nat) (s : State),
    walk s.pc { s with pc := s.pc + BitVec.ofNat 64 n } (LeanRV64D.Functions.execute op) =
      some (RETIRE_SUCCESS, BtcLean.Impl.Btcd.RiscV.execute localOp n s)

private theorem walk_pc (pc : Word) (s : State) :
    walk pc s (get_arch_pc ()) = some (pc, s) := rfl

private theorem walk_next (pc : Word) (s : State) :
    walk pc s (get_next_pc ()) = some (s.pc, s) := rfl

private theorem addLow (a b : Word) :
    Sail.BitVec.extractLsb a 31 0 + Sail.BitVec.extractLsb b 31 0 =
      (a + b).truncate 32 := by
  unfold Sail.BitVec.extractLsb
  bv_decide

private theorem subLow (a b : Word) :
    Sail.BitVec.extractLsb a 31 0 - Sail.BitVec.extractLsb b 31 0 =
      (a - b).truncate 32 := by
  unfold Sail.BitVec.extractLsb
  bv_decide

private theorem shiftAmount (i : BitVec 6) :
    Sail.BitVec.extractLsb i ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0 = i := by
  change i.extractLsb 5 0 = i
  bv_decide

private theorem ltU (x y : Word) :
    zopz0zI_u x y = decide (x.toNat < y.toNat) := by
  simp [zopz0zI_u, Sail.BitVec.toNatInt]

private theorem unsignedBit (x y : Word) :
    zero_extend (m := 64) (bool_to_bit (zopz0zI_u x y)) =
      (if x.toNat < y.toNat then 1 else 0 : Word) := by
  rw [ltU]
  split
  · rw [decide_eq_true (by assumption)]
    rfl
  · rw [decide_eq_false (by assumption)]
    rfl

private theorem itype_effects (i : BitVec 12) (a d : regidx) (kind : iop)
    {decoded : Instruction} (h : normalize (.ITYPE (i, a, d, kind)) = some decoded) :
    Effects (.ITYPE (i, a, d, kind)) decoded := by
  have run : LeanRV64D.Functions.execute (.ITYPE (i, a, d, kind)) =
      execute_ITYPE i a d kind := rfl
  cases kind <;> simp only [normalize, Option.some.injEq, reduceCtorEq] at h
  all_goals
    subst decoded
    intro n s
    rw [run]
    simp only [execute_ITYPE, walk_bind, walk_read, walk_write, walk_pure, Option.bind,
      unsignedBit]
    rfl

private theorem addiw_effects (i : BitVec 12) (a d : regidx)
    {decoded : Instruction} (h : normalize (.ADDIW (i, a, d)) = some decoded) :
    Effects (.ADDIW (i, a, d)) decoded := by
  have run : LeanRV64D.Functions.execute (.ADDIW (i, a, d)) =
      execute_ADDIW i a d := rfl
  simp only [normalize, Option.some.injEq] at h
  all_goals
    subst decoded
    intro n s
    rw [run]
    simp only [execute_ADDIW, walk_bind, walk_read, walk_write, walk_pure, Option.bind]
    rfl

private theorem rtypew_effects (b a d : regidx) (kind : ropw)
    {decoded : Instruction} (h : normalize (.RTYPEW (b, a, d, kind)) = some decoded) :
    Effects (.RTYPEW (b, a, d, kind)) decoded := by
  have run : LeanRV64D.Functions.execute (.RTYPEW (b, a, d, kind)) =
      execute_RTYPEW b a d kind := rfl
  cases kind <;> simp only [normalize, Option.some.injEq, reduceCtorEq] at h
  all_goals
    subst decoded
    intro n s
    rw [run]
    simp only [execute_RTYPEW, walk_bind, walk_read, walk_write, walk_pure, Option.bind]
    simp only [addLow, subLow]
    rfl

private theorem arithShift (a b : Word) :
    shift_bits_right_arith a
      (Sail.BitVec.extractLsb b ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0) =
      a.sshiftRight ((b &&& 63).toNat) := by
  change a.sshiftRight (b.extractLsb 5 0).toNat = _
  have e : (b.extractLsb 5 0).zeroExtend 64 = b &&& 63 := by bv_decide
  rw [← e]
  simp
  congr 1
  omega

private theorem logicalShift (a b : Word) :
    shift_bits_right a
      (Sail.BitVec.extractLsb b ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0) =
      a >>> ((b &&& 63).toNat) := by
  change a >>> (b.extractLsb 5 0).toNat = _
  have e : (b.extractLsb 5 0).zeroExtend 64 = b &&& 63 := by bv_decide
  rw [← e]
  simp
  congr 1
  omega

private theorem productLow (x y : Word) :
    mult_to_bits_half (l := LeanRV64D.Functions.xlen) .Signed .Signed x y .Low = x * y := by
  change ((BitVec.ofInt 129 (x.toInt * y.toInt)).extractLsb' 0 128).extractLsb 63 0 = _
  rw [BitVec.ofInt_mul]
  change ((x.signExtend 129 * y.signExtend 129).extractLsb' 0 128).extractLsb 63 0 = _
  have low (v : BitVec 129) : (v.extractLsb' 0 128).extractLsb 63 0 = v.setWidth 64 := by
    simp only [BitVec.extractLsb, BitVec.extractLsb', Nat.shiftRight_zero,
      BitVec.ofNat_toNat]
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  rw [low, BitVec.setWidth_mul _ _ (by decide)]
  have same (v : Word) : (v.signExtend 129).setWidth 64 = v := by
    ext i hi
    simp [BitVec.getElem_signExtend, hi, show i < 129 by omega]
  rw [same, same]

private theorem productHigh (x y : Word) :
    mult_to_bits_half (l := LeanRV64D.Functions.xlen) .Unsigned .Unsigned x y .High =
      (((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64) := by
  change ((BitVec.ofInt 129 ((x.toNat : Int) * y.toNat)).extractLsb' 0 128).extractLsb
    127 64 = _
  rw [BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.ofNat_toNat]
  have low (v : BitVec 129) : v.extractLsb' 0 128 = v.setWidth 128 := by
    simp [BitVec.extractLsb']
  rw [low, BitVec.setWidth_mul _ _ (by decide)]
  have upper (v : BitVec 128) : v.extractLsb 127 64 = (v >>> 64).truncate 64 := by
    simp only [BitVec.extractLsb, BitVec.extractLsb', ← BitVec.toNat_ushiftRight,
      BitVec.ofNat_toNat]
  rw [upper, BitVec.setWidth_setWidth_of_le _ (by decide),
    BitVec.setWidth_setWidth_of_le _ (by decide)]

private theorem productWord (x y : Word) :
    to_bits_truncate (l := 32) ((Sail.BitVec.extractLsb x 31 0).toInt *
      (Sail.BitVec.extractLsb y 31 0).toInt) = (x * y).truncate 32 := by
  change (BitVec.ofInt 33 ((x.extractLsb 31 0).toInt *
    (y.extractLsb 31 0).toInt)).extractLsb' 0 32 = _
  rw [BitVec.ofInt_mul]
  have low (v : BitVec 33) : v.extractLsb' 0 32 = v.setWidth 32 := by
    simp [BitVec.extractLsb']
  have same (v : Word) : (BitVec.ofInt 33 (v.extractLsb 31 0).toInt).setWidth 32 =
      v.setWidth 32 := by
    change ((v.extractLsb 31 0).signExtend 33).setWidth 32 = _
    bv_decide
  rw [low, BitVec.setWidth_mul _ _ (by decide), same, same]
  exact (BitVec.setWidth_mul _ _ (by decide)).symm

private theorem mulw_effects (b a d : regidx) {decoded : Instruction}
    (h : normalize (.MULW (b, a, d)) = some decoded) :
    Effects (.MULW (b, a, d)) decoded := by
  have run : LeanRV64D.Functions.execute (.MULW (b, a, d)) = execute_MULW b a d := rfl
  simp only [normalize, Option.some.injEq] at h
  subst decoded
  intro n s
  rw [run]
  simp only [execute_MULW, walk_bind, walk_read, walk_write, walk_pure, Option.bind]
  rw [productWord]
  rfl

private theorem mul_effects (b a d : regidx) (kind : mul_op)
    {decoded : Instruction} (h : normalize (.MUL (b, a, d, kind)) = some decoded) :
    Effects (.MUL (b, a, d, kind)) decoded := by
  have run : LeanRV64D.Functions.execute (.MUL (b, a, d, kind)) = execute_MUL b a d kind := rfl
  rcases kind with ⟨part, x, y⟩
  cases part <;> cases x <;> cases y <;>
    simp only [normalize, Option.some.injEq, reduceCtorEq] at h
  all_goals
    subst decoded
    intro n s
    rw [run]
    simp only [execute_MUL, walk_bind, walk_read, walk_write, walk_pure, Option.bind,
      productLow, productHigh]
    rfl

private theorem rtype_effects (b a d : regidx) (kind : rop)
    {decoded : Instruction} (h : normalize (.RTYPE (b, a, d, kind)) = some decoded) :
    Effects (.RTYPE (b, a, d, kind)) decoded := by
  have run : LeanRV64D.Functions.execute (.RTYPE (b, a, d, kind)) =
      execute_RTYPE b a d kind := rfl
  cases kind <;> simp only [normalize, Option.some.injEq, reduceCtorEq] at h
  all_goals
    subst decoded
    intro n s
    rw [run]
    simp only [execute_RTYPE, walk_bind, walk_read, walk_write, walk_pure, Option.bind,
      unsignedBit, arithShift, logicalShift]
    rfl

private theorem utype_effects (i : BitVec 20) (d : regidx) (kind : uop)
    {decoded : Instruction} (h : normalize (.UTYPE (i, d, kind)) = some decoded) :
    Effects (.UTYPE (i, d, kind)) decoded := by
  have run : LeanRV64D.Functions.execute (.UTYPE (i, d, kind)) =
      execute_UTYPE i d kind := rfl
  cases kind <;> simp only [normalize, Option.some.injEq] at h
  all_goals
    subst decoded
    intro n s
    rw [run]
    simp only [execute_UTYPE, walk_bind, walk_pc, walk_write, walk_pure, Option.bind]
    rfl

private theorem shiftiop_effects (i : BitVec 6) (a d : regidx) (kind : sop)
    {decoded : Instruction} (h : normalize (.SHIFTIOP (i, a, d, kind)) = some decoded) :
    Effects (.SHIFTIOP (i, a, d, kind)) decoded := by
  have run : LeanRV64D.Functions.execute (.SHIFTIOP (i, a, d, kind)) =
      execute_SHIFTIOP i a d kind := rfl
  cases kind <;> simp only [normalize, Option.some.injEq] at h
  all_goals
    subst decoded
    intro n s
    rw [run]
    simp only [execute_SHIFTIOP, walk_bind, walk_read, walk_write, walk_pure, Option.bind]
    rw [shiftAmount]
    rfl

private theorem lowWord (x : Word) :
    Sail.BitVec.extractLsb x 31 0 = x.truncate 32 := by
  unfold Sail.BitVec.extractLsb
  bv_decide

private theorem shiftiwop_effects (i : BitVec 5) (a d : regidx) (kind : sopw)
    {decoded : Instruction} (h : normalize (.SHIFTIWOP (i, a, d, kind)) = some decoded) :
    Effects (.SHIFTIWOP (i, a, d, kind)) decoded := by
  have run : LeanRV64D.Functions.execute (.SHIFTIWOP (i, a, d, kind)) =
      execute_SHIFTIWOP i a d kind := rfl
  cases kind <;> simp only [normalize, Option.some.injEq] at h
  all_goals
    subst decoded
    intro n s
    rw [run]
    simp only [execute_SHIFTIWOP, walk_bind, walk_read, walk_write, walk_pure, Option.bind]
    rw [lowWord]
    rfl

private theorem walk_lift {α β : Type} (pc : Word) (s : State) (m : SailM α)
    (k : α → SailME β β) :
    walk pc s (SailME.run (liftM m >>= k)) =
      (walk pc s m).bind (fun u => walk pc u.2 (SailME.run (k u.1))) := by
  have push : SailME.run (liftM m >>= k) = m >>= fun a => SailME.run (k a) := by
    simp only [SailME.run, PreSail.PreSailME.run, ExceptT.run_bind, liftM, monadLift,
      MonadLift.monadLift, ExceptT.lift, ExceptT.run_mk, bind_assoc, map_eq_pure_bind, pure_bind]
  rw [push, walk_bind]

private theorem walk_zca (pc : Word) (s : State) :
    walk pc s (currentlyEnabled .Ext_Zca) = some (true, s) := by with_unfolding_all rfl

private theorem walk_noLP (pc : Word) (s : State) :
    walk pc s (currentlyEnabled .Ext_Zicfilp) = some (false, s) := by with_unfolding_all rfl

private theorem walk_assert {policy : Reservability} (memory : Bool)
    (pc : Word) (s : State) (msg : String) :
    interpret policy memory pc s (LeanRV64D.assert true msg) = some ((), s) := rfl

private theorem walk_jump (pc : Word) (s : State) (target : Word)
    (low : BitVec.access target 0 = 0#1) :
    walk pc s (jump_to target) = some (RETIRE_SUCCESS, { s with pc := target }) := by
  cases bit : bit_to_bool (BitVec.access target 1) <;>
    simp only [jump_to, ext_control_check_pc, low, bit, beq_self_eq_true, walk_lift,
      walk_assert, Option.bind, walk_zca, Bool.false_eq_true, ↓reduceIte, pure_bind] <;> rfl

private theorem walk_elp (pc : Word) (s : State) (a : regidx) :
    walk pc s (update_elp_state a) = some ((), s) := by
  simp only [update_elp_state, walk_bind, walk_noLP, Option.bind]
  rfl

private theorem walk_arch (pc : Word) (s : State) :
    interpret (α := Word) .RsrvNone false pc s (readReg .PC) = some (pc, s) := rfl

private theorem jumpAddress (w : Word) :
    BitVec.update w 0 0#1 = w &&& ~~~1 := by
  unfold BitVec.update BitVec.updateSubrange'
  bv_decide

private theorem geU (x y : Word) :
    zopz0zKzJ_u x y = decide (y.toNat ≤ x.toNat) := by
  simp [zopz0zKzJ_u, Sail.BitVec.toNatInt, ge_iff_le]

private theorem ltS (x y : Word) :
    zopz0zI_s x y = decide (x.toInt < y.toInt) := rfl

private theorem geS (x y : Word) :
    zopz0zKzJ_s x y = decide (y.toInt ≤ x.toInt) := rfl

/-- The operations agree when the successor PC is halfword aligned. -/
def AlignedEffects (op : instruction) (localOp : Instruction) : Prop :=
  ∀ (n : Nat) (s : State),
    BitVec.access (BtcLean.Impl.Btcd.RiscV.execute localOp n s).pc 0 = 0#1 →
    walk s.pc { s with pc := s.pc + BitVec.ofNat 64 n } (LeanRV64D.Functions.execute op) =
      some (RETIRE_SUCCESS, BtcLean.Impl.Btcd.RiscV.execute localOp n s)

private theorem jal_effects (i : BitVec 21) (d : regidx) :
    AlignedEffects (.JAL (i, d)) (.jal (regNo d) (i.signExtend 64)) := by
  intro n s low
  change BitVec.access (s.pc + sign_extend (m := 64) i) 0 = 0#1 at low
  change walk _ _ (execute_JAL i d) = _
  simp only [execute_JAL, walk_bind, walk_next, walk_arch, walk_jump _ _ _ low,
    RETIRE_SUCCESS, walk_write, walk_pure, Option.bind]
  rfl

private theorem jalr_effects (i : BitVec 12) (a d : regidx) :
    AlignedEffects (.JALR (i, a, d)) (.jalr (regNo d) (regNo a) (i.signExtend 64)) := by
  intro n s low
  change BitVec.access ((reg s.regs (regNo a) + sign_extend (m := 64) i) &&& ~~~1) 0 = 0#1 at low
  change walk _ _ (execute_JALR i a d) = _
  simp only [execute_JALR, walk_bind, walk_elp, walk_next, walk_read, jumpAddress, walk_pure,
    walk_jump _ _ _ low, RETIRE_SUCCESS, walk_write, Option.bind]
  rfl

private theorem branch_effects (i : BitVec 13) (b a : regidx) (kind : bop)
    {decoded : Instruction} (h : normalize (.BTYPE (i, b, a, kind)) = some decoded) :
    AlignedEffects (.BTYPE (i, b, a, kind)) decoded := by
  have run : LeanRV64D.Functions.execute (.BTYPE (i, b, a, kind)) = execute_BTYPE i b a kind := rfl
  cases kind <;> simp only [normalize, Option.some.injEq] at h
  all_goals
    subst decoded
    intro n s low
    rw [run]
    simp only [execute_BTYPE, walk_bind, walk_read, walk_pure, Option.bind, ltU, geU, ltS, geS]
    simp only [BtcLean.Impl.Btcd.RiscV.execute] at low ⊢
    split
    · simp only [walk_bind, walk_arch, Option.bind]
      rw [ite_eq_left (by assumption)] at low
      exact walk_jump _ _ _ low
    · rfl

/-- These operations need no data memory interface. -/
def registerOnly : Instruction → Bool
  | .addi .. | .andi .. | .xori .. | .ori .. | .addiw .. | .addw .. | .subw .. | .lui .. | .auipc ..
  | .sltiu .. | .sll .. | .srl .. | .mul .. | .mulhu .. | .mulw ..
  | .sltu .. | .fence | .add .. | .sub .. | .bor .. | .band .. | .bxor ..
  | .slli .. | .srli .. | .srai .. | .slliw .. | .srliw .. | .sraiw .. | .sra ..
  | .beq .. | .bne .. | .blt .. | .bge .. | .bltu .. | .bgeu ..
  | .jal .. | .jalr .. => true
  | _ => false

private theorem Effects.aligned {raw : instruction} {op : Instruction}
    (h : Effects raw op) : AlignedEffects raw op := fun n s _ => h n s

private theorem fence_effects :
    Effects (.FENCE (0, 15, 15, .Regidx 0, .Regidx 0)) .fence := by
  intro n s
  with_unfolding_all rfl

/-- Every normalized register or control operation agrees with Sail
on all inputs with an aligned successor. -/
theorem register_effects (raw : instruction) (op : Instruction)
    (ok : normalize raw = some op) (kind : registerOnly op) :
    AlignedEffects raw op := by
  unfold normalize at ok
  split at ok
  all_goals try cases Option.some.inj ok
  all_goals try contradiction
  all_goals try simp only [registerOnly] at kind
  all_goals
    first
    | with_reducible apply jal_effects
    | with_reducible apply jalr_effects
    | with_reducible apply branch_effects
      rfl
    | exact fence_effects.aligned
    | apply Effects.aligned
      first
      | with_reducible apply itype_effects
      | with_reducible apply addiw_effects
      | with_reducible apply rtypew_effects
      | with_reducible apply mul_effects
      | with_reducible apply mulw_effects
      | with_reducible apply rtype_effects
      | with_reducible apply utype_effects
      | with_reducible apply shiftiop_effects
      | with_reducible apply shiftiwop_effects
      rfl

private theorem readonly_walk {α : Type} (pc : Word) (s : State) {m : SailM α} {x : α}
    (h : readOnly m = some x) : walk pc s m = some (x, s) := by
  induction m with
  | pure y =>
    cases Option.some.inj h
    rfl
  | impure event k ih =>
    cases event with
    | error => contradiction
    | ok op =>
      cases op <;> try contradiction
      case regRead r =>
        rw [readOnly] at h
        rw [interpret, observeWith, observe]
        cases eq : config r with
        | none => rw [eq] at h; contradiction
        | some v =>
          rw [eq] at h
          exact ih v h

private theorem low_zero {a : Word} (even : a.toNat % 2 = 0) :
    BitVec.access a 0 = 0#1 := by
  have h : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [even]
  simp [BitVec.access, h]

/-! ## Ordinary RAM transactions and physical access checks -/

private theorem ram_read (pc : Word) (s : State) (a : Word) (w : Nat) :
    ramWalk pc s (read_ram .Read_plain (.Physaddr a) w false) =
      some (((readLE s.mem a w).truncate (8 * w), ()), s) := by rfl

private theorem ram_write (pc : Word) (s : State) (a : Word) (w : Nat) (v : BitVec (8 * w)) :
    ramWalk pc s (write_ram .Write_plain (.Physaddr a) w v ()) =
      some (true, { s with mem := storeLE w s.mem a (v.zeroExtend 64) }) := by rfl

private theorem flat_load (pc : Word) (s : State) (a : Word) :
    ramWalk pc s (translateAddr (.Virtaddr a) (.Load .Data)) =
      some (.Ok (.Physaddr a, .PBMT_PMA, ()), s) := by with_unfolding_all rfl

private theorem flat_store (pc : Word) (s : State) (a : Word) :
    ramWalk pc s (translateAddr (.Virtaddr a) (.Store .Data)) =
      some (.Ok (.Physaddr a, .PBMT_PMA, ()), s) := by with_unfolding_all rfl

private theorem pa_zero (a : Word) :
    pm_transform_PA (.Virtaddr a) 0 = .Virtaddr a := by
  change virtaddr.Virtaddr ((a.extractLsb 63 0).zeroExtend 64) = _
  congr 1
  bv_decide

private theorem pm_load (pc : Word) (s : State) (a : Word) :
    ramWalk pc s (transform_effective_address (.Virtaddr a) (.Load .Data)) =
      some (.Virtaddr a, s) := by
  conv => rhs; rw [← pa_zero a]
  with_unfolding_all rfl

private theorem pm_store (pc : Word) (s : State) (a : Word) :
    ramWalk pc s (transform_effective_address (.Virtaddr a) (.Store .Data)) =
      some (.Virtaddr a, s) := by
  conv => rhs; rw [← pa_zero a]
  with_unfolding_all rfl

/-- An ordinary scalar access fits in the memory region and avoids devices. -/
structure Ordinary (a : Word) (w : Nat) : Prop where
  /-- These are the scalar widths of the normalized operations. -/
  width : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8
  /-- The address is naturally aligned. -/
  aligned : a.toNat % w = 0
  /-- The last byte is in the physical memory region. -/
  fits : a.toNat + w ≤ 2 ^ 56
  /-- No byte overlaps the interrupt controller. -/
  outside : a.toNat + w ≤ 33554432 ∨ 34340864 ≤ a.toNat

private theorem alignedP {a : Word} {w : Nat} (h : Ordinary a w) :
    is_aligned_paddr (.Physaddr a) w = true := by
  change (Int.tmod (↑a.toNat) (↑w) == 0) = true
  simp [Int.tmod, h.aligned]

private theorem alignedV {a : Word} {w : Nat} (h : Ordinary a w) :
    is_aligned_vaddr (.Virtaddr a) w = true := alignedP h

private theorem width_bits (w : Nat) : to_bits (l := 64) w = BitVec.ofNat 64 w := by
  apply BitVec.eq_of_toNat_eq
  simp [to_bits, get_slice_int, BitVec.ofInt_natCast]

private theorem ram_match {policy : Reservability} {a : Word} {w : Nat} (h : Ordinary a w) :
    matching_pma_region [ramProfile policy] (.Physaddr a) w = some (ramProfile policy) := by
  have small : w ≤ 8 := by rcases h.width with rfl | rfl | rfl | rfl <;> decide
  have range : range_subset a (BitVec.ofNat 64 w) 0 0x100000000000000 = true := by
    simp [range_subset, zopz0zIzJ_u, Sail.BitVec.toNatInt, BitVec.toNat_add]
    have := h.fits
    omega
  unfold matching_pma_region
  rw [width_bits]
  have addr : zero_extend (m := 64) (bits_of_physaddr (.Physaddr a)) = a := by
    change a.zeroExtend 64 = a
    simp
  rw [addr, matching_pma_region_bits_range]
  change (if range_subset a (BitVec.ofNat 64 w) 0 0x100000000000000 then
    some (ramProfile policy) else _) = _
  rw [range]
  rfl

private theorem no_clint {a : Word} {w : Nat} (h : Ordinary a w) :
    within_clint (.Physaddr a) w = pure false := by
  have small : 0 < w := by rcases h.width with rfl | rfl | rfl | rfl <;> decide
  change pure (decide ((33554432 : Int) ≤ ↑a.toNat) &&
    decide ((↑a.toNat : Int) + ↑w ≤ 34340864)) = _
  have := h.outside
  congr 1
  simp
  omega

private theorem pmp_match {a : Word} {w : Nat} (h : Ordinary a w) :
    pmpMatchAddr (.Physaddr a) (to_bits (l := 64) w) ramConfig ramAddress 0 =
      pure .PMP_Match := by
  have small : 0 < w ∧ w ≤ 8 := by rcases h.width with rfl | rfl | rfl | rfl <;> decide
  rw [width_bits]
  change (pure (pmpRangeMatch 0 (2^56) a.toNat (BitVec.ofNat 64 w).toNat) :
    SailM pmpAddrMatch) = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show w < 2^64 by omega)]
  have := h.fits
  unfold pmpRangeMatch
  simp only [Nat.cast_zero, Nat.reducePow, Bool.or_eq_true, decide_eq_true_eq, zero_le,
    decide_true, Nat.cast_ofNat, Bool.true_and]
  split_ifs <;> first | rfl | omega

private theorem mmio_read_off {policy : Reservability}
    (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w) :
    interpret policy true pc s (within_mmio_readable (.Physaddr a) w) = some (false, s) := by
  unfold within_mmio_readable
  rw [no_clint h]
  with_unfolding_all rfl

private theorem mmio_write_off (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w) :
    ramWalk pc s (within_mmio_writable (.Physaddr a) w) = some (false, s) := by
  unfold within_mmio_writable
  rw [no_clint h]
  with_unfolding_all rfl

private theorem runLift {α β : Type} (m : SailM α) :
    ExceptT.run (liftM m : SailME β α) = m >>= fun v => pure (.ok v) := by
  change ExceptT.run (ExceptT.lift m) = _
  rw [ExceptT.run_lift, map_eq_pure_bind]

private theorem runOk {ε α β : Type} (k : α → ExceptT ε SailM β) (x : α) :
    ExceptT.bindCont k (.ok x) = ExceptT.run (k x) := rfl

private theorem read_pma {policy : Reservability} (pc : Word) (s : State) :
    interpret policy true pc s (readReg .pma_regions) = some ([ramProfile policy], s) := by rfl

private theorem read_pmp {policy : Reservability} (pc : Word) (s : State) :
    interpret policy true pc s (readReg .pmpcfg_n) = some (ramConfigs, s) := by rfl

private theorem pmp_base {policy : Reservability} (pc : Word) (s : State) :
    interpret policy true pc s (pmpReadAddrReg 0) = some (ramAddress, s) := by rfl

local macro "sail_simp" : tactic =>
  `(tactic| simp only [SailME.run, PreSail.PreSailME.run, ExceptT.run_bind, ExceptT.run_pure,
    runLift, runOk, bind_assoc, pure_bind, walk_bind, walk_pure, Option.bind_some,
    read_pma, read_pmp, pmp_base, Functions.not, Bool.not_false, Bool.not_true,
    Bool.false_and, Bool.true_and, Bool.true_or,
    ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, Int.reduceToNat,
    sys_misaligned_order_decreasing, show (bne SATPMode.Bare SATPMode.Bare) = false from rfl,
    show ((0 : Int) >b 0) = false from rfl])

private theorem pm_check (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w)
    {op : MemoryAccessType mem_payload} (kind : op = .Load .Data ∨ op = .Store .Data) :
    ramWalk pc s (check_pma_with_pmp_priority op .PBMT_PMA .User (.Physaddr a) w false) =
      some (.Ok ⟨.CannotSplit, 0⟩, s) := by
  unfold check_pma_with_pmp_priority pmaCheck
  sail_simp
  erw [read_pma, Option.bind_some, ram_match h]
  rcases kind with rfl | rfl <;> sail_simp <;>
    simp only [walk_assert, Option.bind_some, show
      (override_PMA (ramProfile .RsrvNone).attributes .PBMT_PMA).readable = true from rfl, show
      (override_PMA (ramProfile .RsrvNone).attributes .PBMT_PMA).writable = true from rfl,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, mag_pma_check, alignedP h,
      Bool.true_or] <;> with_unfolding_all rfl

private theorem pp_check (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w)
    {op : MemoryAccessType mem_payload} (kind : op = .Load .Data ∨ op = .Store .Data) :
    ramWalk pc s (pmpCheck (.Physaddr a) w op .User) =
      some (none, s) := by
  unfold pmpCheck
  simp only [show (sys_pmp_count == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    forIn, forIn', IntRange.forIn']
  rw [IntRange.forIn'.loop]
  rw [dite_eq_left (by decide)]
  sail_simp
  erw [read_pmp, Option.bind_some]
  sail_simp
  erw [pmp_match h, walk_pure, Option.bind_some]
  rcases kind with rfl | rfl <;> with_unfolding_all rfl

private theorem unsplit (a : physaddr) (w g : Nat) :
    split_misaligned a w g .CannotSplit = pure ((1 : Int), (w : Int)) := by
  cases a
  rfl

private theorem plainRead : read_kind_of_flags false false false = pure .Read_plain := rfl

private theorem plainWrite : write_kind_of_flags false false false = pure .Write_plain := rfl

-- Aligned loads, store announcements and stores all use a single RAM transaction.
local macro "one_chunk " addr:term:max kind:term:max : tactic =>
  `(tactic| (
    sail_simp
    simp only [unsplit, $kind:term, walk_pure, Option.bind_some, Int.toNat_natCast,
      misaligned_order, sys_misaligned_order_decreasing, Bool.false_eq_true, ↓reduceIte,
      Int.reduceToNat, untilFuelM, untilFuelM.go]
    sail_simp
    simp only [walk_assert, Option.bind_some, bits_of_physaddr, Int.natCast_zero, Int.zero_mul,
      show Sail.BitVec.addInt $addr 0 = $addr by simp [Sail.BitVec.addInt]]))

private theorem checked_read (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w) :
    ramWalk pc s (checked_mem_read (.Load .Data) .PBMT_PMA .User (.Physaddr a) w
      false false false false) = some (.Ok ((readLE s.mem a w).truncate (8 * w), ()), s) := by
  unfold checked_mem_read
  sail_simp
  erw [pm_check pc s h (Or.inl rfl), Option.bind_some]
  one_chunk a plainRead
  erw [pp_check pc s h (Or.inl rfl), Option.bind_some]
  sail_simp
  erw [mmio_read_off pc s h, Option.bind_some]
  sail_simp
  rcases h.width with rfl | rfl | rfl | rfl <;>
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros,
      default_meta, BitVec.truncate]

private theorem checked_write (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w)
    (v : BitVec (8 * w)) :
    ramWalk pc s (checked_mem_write (.Physaddr a) w v (.Store .Data) .PBMT_PMA .User ()
      false false false) = some (.Ok true,
        { s with mem := storeLE w s.mem a (v.zeroExtend 64) }) := by
  unfold checked_mem_write
  sail_simp
  erw [pm_check pc s h (Or.inr rfl), Option.bind_some]
  one_chunk a plainWrite
  erw [pp_check pc s h (Or.inr rfl), Option.bind_some]
  sail_simp
  erw [mmio_write_off pc s h, Option.bind_some]
  sail_simp
  rcases h.width with rfl | rfl | rfl | rfl <;>
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem walk_status {policy : Reservability} (pc : Word) (s : State) :
    interpret policy true pc s (readReg .mstatus) = some (0xA00000000#64, s) := by rfl

private theorem walk_user {policy : Reservability} (pc : Word) (s : State) :
    interpret policy true pc s (readReg .cur_privilege) = some (.User, s) := by rfl

private theorem walk_priv {policy : Reservability}
    (pc : Word) (s : State) (op : MemoryAccessType mem_payload) :
    interpret policy true pc s (effectivePrivilege op 0xA00000000#64 .User) = some (.User, s) := by
  cases op <;> with_unfolding_all rfl

local macro "walk_as_user" : tactic =>
  `(tactic| erw [walk_status, Option.bind_some, walk_user, Option.bind_some,
    walk_priv, Option.bind_some])

private theorem announce (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w) :
    ramWalk pc s (mem_write_ea (.Physaddr a) w (.Store .Data) .PBMT_PMA false false false) =
      some (.Ok (), s) := by
  unfold mem_write_ea
  sail_simp
  walk_as_user
  erw [pm_check pc s h (Or.inr rfl), Option.bind_some]
  one_chunk a plainWrite
  erw [pp_check pc s h (Or.inr rfl), Option.bind_some]
  with_unfolding_all rfl

private theorem load_mem (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w) :
    ramWalk pc s (mem_read (.Load .Data) .PBMT_PMA (.Physaddr a) w false false false) =
      some (.Ok ((readLE s.mem a w).truncate (8 * w)), s) := by
  unfold mem_read mem_read_priv mem_read_priv_meta
  sail_simp
  walk_as_user
  erw [checked_read pc s h, Option.bind_some]
  rfl

private theorem store_mem (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w)
    (v : BitVec (8 * w)) :
    ramWalk pc s (mem_write_value (.Physaddr a) w v (.Store .Data) .PBMT_PMA false false false) =
      some (.Ok true, { s with mem := storeLE w s.mem a (v.zeroExtend 64) }) := by
  unfold mem_write_value mem_write_value_meta mem_write_value_priv_meta
  sail_simp
  walk_as_user
  erw [checked_write pc s h, Option.bind_some]

/-! ## Aligned virtual accesses with address translation disabled -/

private theorem page (a : Word) (w : Nat) (h : Ordinary a w) :
    split_on_page_boundary a w = pure ((w : Int), (0 : Int)) := by
  have small : w ≤ 8 := by rcases h.width with rfl | rfl | rfl | rfl <;> decide
  have al : a % BitVec.ofNat 64 w = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show w < 2^64 by omega)]
    exact h.aligned
  have same : (a &&& 0xfffffffffffff000#64) =
      ((a + BitVec.ofNat 64 w - 1) &&& 0xfffffffffffff000#64) := by
    rcases h.width with rfl | rfl | rfl | rfl <;> clear * - al <;> bv_decide
  unfold split_on_page_boundary
  dsimp only
  rw [ite_eq_left]
  rw [beq_iff_eq]
  have mask : Sail.BitVec.updateSubrange (ones (n := 64)) 11 0 (zeros (n := 12)) =
      0xfffffffffffff000#64 := by decide +kernel
  erw [mask]
  simpa [Sail.BitVec.subInt, Sail.BitVec.addInt, BitVec.ofInt_natCast] using same

private theorem translate_read (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w) :
    ramWalk pc s (translate_and_read_value (.Virtaddr a) w (.Load .Data) false false false) =
      some (.Ok (.Physaddr a, (readLE s.mem a w).truncate (8 * w)), s) := by
  unfold translate_and_read_value
  erw [walk_bind, flat_load, Option.bind_some]
  simp only [walk_bind, load_mem _ _ h, Option.bind_some, walk_pure]

private theorem bare {policy : Reservability} (pc : Word) (s : State) :
    interpret policy true pc s (translationMode .User)
    = some (.Bare, s) := by with_unfolding_all rfl

private theorem read_addr (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w) :
    ramWalk pc s (vmem_read_addr (.Virtaddr a) w (.Load .Data) false false false) =
      some (.Ok ((readLE s.mem a w).truncate (8 * w)), s) := by
  unfold vmem_read_addr
  simp only [alignedV h, bits_of_virtaddr, page a w h]
  sail_simp
  walk_as_user
  erw [bare, Option.bind_some]
  sail_simp
  simp only [gt_iff_lt, lt_self_iff_false, decide_false, Bool.and_false, Bool.false_eq_true,
    ↓dreduceIte, Int.toNat_natCast, Nat.sub_zero, BitVec.truncate_eq_setWidth]
  erw [translate_read pc s h, Option.bind_some]
  sail_simp
  rcases h.width with rfl | rfl | rfl | rfl <;>
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.truncate]

private theorem write_addr (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w)
    (v : BitVec (8 * w)) :
    ramWalk pc s (vmem_write_addr (.Virtaddr a) w v (.Store .Data) false false false) =
      some (.Ok true, { s with mem := storeLE w s.mem a (v.zeroExtend 64) }) := by
  unfold vmem_write_addr
  simp only [alignedV h, bits_of_virtaddr, page a w h]
  sail_simp
  walk_as_user
  erw [bare, Option.bind_some]
  sail_simp
  erw [flat_store, Option.bind_some]
  sail_simp
  erw [walk_assert]
  simp only [Option.bind_some, Int.toNat_natCast]
  erw [announce pc s h, Option.bind_some]
  sail_simp
  erw [store_mem pc s h, Option.bind_some]
  sail_simp
  rcases h.width with rfl | rfl | rfl | rfl <;>
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem data_addr (pc : Word) (s : State) (a : regidx) (off : Word) (w : Nat)
    {op : MemoryAccessType mem_payload} (kind : op = .Load .Data ∨ op = .Store .Data) :
    ramWalk pc s (get_transformed_data_addr a off op w) =
      some (.Ext_DataAddr_OK (.Virtaddr (reg s.regs (regNo a) + off)), s) := by
  unfold get_transformed_data_addr ext_data_get_addr
  rcases kind with rfl | rfl <;>
    simp only [walk_bind, walk_read, Option.bind_some, walk_pure, pm_load, pm_store]

private theorem read_vmem (pc : Word) (s : State) (a : regidx) (off : Word) (w : Nat)
    (h : Ordinary (reg s.regs (regNo a) + off) w) :
    ramWalk pc s (vmem_read a off w (.Load .Data) false false false) =
      some (.Ok ((readLE s.mem (reg s.regs (regNo a) + off) w).truncate (8 * w)), s) := by
  unfold vmem_read
  sail_simp
  erw [data_addr pc s a off w (Or.inl rfl), Option.bind_some]
  sail_simp
  erw [read_addr pc s h, Option.bind_some]
  rfl

private theorem write_vmem (pc : Word) (s : State) (a : regidx) (off : Word) (w : Nat)
    (h : Ordinary (reg s.regs (regNo a) + off) w) (v : BitVec (8 * w)) :
    ramWalk pc s (vmem_write a off w v (.Store .Data) false false false) =
      some (.Ok true,
        { s with mem := storeLE w s.mem (reg s.regs (regNo a) + off) (v.zeroExtend 64) }) := by
  unfold vmem_write
  sail_simp
  erw [data_addr pc s a off w (Or.inr rfl), Option.bind_some]
  sail_simp
  erw [write_addr pc s h v, Option.bind_some]
  rfl

private theorem fitsWidth {a : Word} {w : Nat} (h : Ordinary a w) :
    (w ≤b Functions.xlen_bytes) = true := by rcases h.width with rfl | rfl | rfl | rfl <;> rfl

private theorem load_effects (pc : Word) (s : State) (a d : regidx) (i : BitVec 12)
    (u : Bool) (w : Nat) (h : Ordinary (reg s.regs (regNo a) + i.signExtend 64) w) :
    ramWalk pc s (execute_LOAD i a d u w) =
      some (RETIRE_SUCCESS, { s with
        regs := put s.regs (regNo d)
          (extend_value u ((readLE s.mem (reg s.regs (regNo a) + i.signExtend 64)
            w).truncate (8 * w))) }) := by
  unfold execute_LOAD
  simp only [fitsWidth h, walk_bind, walk_assert, Option.bind_some]
  erw [read_vmem pc s a _ w h, Option.bind_some]
  simp only [walk_bind, walk_write, Option.bind_some, walk_pure]

private theorem low_store (m : Memory) (a v : Word) (w : Nat) (h : Ordinary a w) :
    storeLE w m a ((Sail.BitVec.extractLsb v (↑w * 8 - 1 : Int).toNat 0).setWidth
      (8 * w) |>.zeroExtend 64) = storeLE w m a v := by
  funext p
  unfold storeLE
  dsimp only
  split
  · rename_i lt
    generalize (p - a).toNat = k at lt ⊢
    rcases h.width with rfl | rfl | rfl | rfl <;> interval_cases k <;>
      simp [Sail.BitVec.extractLsb, BitVec.extractLsb] <;> bv_decide
  · rfl

private theorem store_effects (pc : Word) (s : State) (a b : regidx) (i : BitVec 12)
    (w : Nat) (h : Ordinary (reg s.regs (regNo a) + i.signExtend 64) w) :
    ramWalk pc s (execute_STORE i b a w) =
      some (RETIRE_SUCCESS, { s with
        mem := storeLE w s.mem
          (reg s.regs (regNo a) + i.signExtend 64) (reg s.regs (regNo b)) }) := by
  unfold execute_STORE
  simp only [fitsWidth h, walk_bind, walk_assert, walk_read, walk_pure, Option.bind_some]
  erw [write_vmem pc s a _ w h, Option.bind_some]
  simp only [walk_pure, low_store _ _ _ _ h]

private theorem extend_unsigned (m : Memory) (addr : Word) (w : Nat) (h : Ordinary addr w) :
    extend_value true ((readLE m addr w).truncate (8 * w)) = readLE m addr w := by
  rcases h.width with rfl | rfl | rfl | rfl <;>
    simp only [extend_value, ↓reduceIte, zero_extend, Sail.BitVec.zeroExtend, readLE] <;>
    bv_decide

/-- The platform admits every permitted data byte as RAM below 2^56,
outside the core-local interrupt controller. -/
def UserRAM (p : Permissions) : Prop :=
  ∀ a : Word, p.readable a ∨ p.writable a →
    a.toNat < 2 ^ 56 ∧ (a.toNat < 33554432 ∨ 34340864 ≤ a.toNat)

/-- The local permissions cover the data access in this platform. -/
def OrdinaryData (r : Nat → Word) (op : Instruction) : Prop :=
  ∃ p, UserRAM p ∧ Allowed p r op

private theorem ordinary_access {p : Permissions} (ramOK : UserRAM p)
    {permit : Word → Prop} {a : Word} {w : Nat} (access : DataAccess permit a w)
    (kind : permit = p.readable ∨ permit = p.writable)
    (size : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) : Ordinary a w := by
  have pos : 0 < w := by omega
  have bound := access.2.1
  have byte (i : Nat) (hi : i < w) :
      a.toNat + i < 2 ^ 56 ∧ (a.toNat + i < 33554432 ∨ 34340864 ≤ a.toNat + i) := by
    have h := access.2.2 i hi
    have step := ramOK (a + BitVec.ofNat 64 i) (by rcases kind with rfl | rfl <;> tauto)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)] at step
    exact step
  have last := byte (w - 1) (by omega)
  refine ⟨size, access.1, by omega, ?_⟩
  by_contra bad
  have first := byte 0 pos
  have mid := byte (33554432 - a.toNat) (by omega)
  omega

private theorem byte_sign (m : Memory) (a : Word) :
    extend_value false ((readLE m a 1).truncate (8 * 1)) = (m a).signExtend 64 := by
  rw [readByte]
  change (((m a).zeroExtend 64).truncate 8).signExtend 64 = _
  bv_decide

/-- Every normalized instruction retires in Sail with the exact local state
when its data access is ordinary and its successor PC is aligned. -/
theorem execute_effects (raw : instruction) (op : Instruction) (n : Nat) (s : State)
    (ok : normalize raw = some op) (data : OrdinaryData s.regs op)
    (aligned : BitVec.access (BtcLean.Impl.Btcd.RiscV.execute op n s).pc 0 = 0#1) :
    ramWalk s.pc { s with pc := s.pc + BitVec.ofNat 64 n } (LeanRV64D.Functions.execute raw) =
      some (RETIRE_SUCCESS, BtcLean.Impl.Btcd.RiscV.execute op n s) := by
  by_cases kind : registerOnly op
  · exact enable_ram (register_effects raw op ok kind n s aligned)
  obtain ⟨p, ramOK, data⟩ := data
  unfold normalize at ok
  split at ok
  all_goals try cases Option.some.inj ok
  all_goals try contradiction
  all_goals try simp only [registerOnly] at kind
  all_goals try
    rename_i br
    cases br <;> exact False.elim (kind rfl)
  all_goals
    simp only [Allowed] at data
    have data := ordinary_access ramOK data (by first | left; rfl | right; rfl) (by decide)
    simp only [LeanRV64D.Functions.execute, BtcLean.Impl.Btcd.RiscV.execute]
    first
    | erw [store_effects _ { s with pc := s.pc + BitVec.ofNat 64 n } _ _ _ _ data]
    | erw [load_effects _ { s with pc := s.pc + BitVec.ofNat 64 n } _ _ _ _ _ data]
  all_goals
    first
    | rfl
    | rw [byte_sign]
    | rw [extend_unsigned _ _ _ data]
    | rw [show ∀ v : Word, extend_value false (v.truncate (8 * 8)) = v from by
        intro v
        change (v.truncate 64).signExtend 64 = v
        bv_decide]

/-! ## The single-hart, reservable RAM profile -/

local notation "reserveWalk" => interpret Reservability.RsrvEventual true

private def reservedAccess : MemoryAccessType mem_payload :=
  .LoadReserved (true, false, .Data)

private theorem acquire_flat_load (pc : Word) (s : State) (a : Word) :
    reserveWalk pc s (translateAddr (.Virtaddr a) reservedAccess) =
      some (.Ok (.Physaddr a, .PBMT_PMA, ()), s) := by with_unfolding_all rfl

private theorem acquire_pm_load (pc : Word) (s : State) (a : Word) :
    reserveWalk pc s (transform_effective_address (.Virtaddr a) reservedAccess) =
      some (.Virtaddr a, s) := by
  conv => rhs; rw [← pa_zero a]
  with_unfolding_all rfl

private theorem acquire_pm_check (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w) :
    reserveWalk pc s (check_pma_with_pmp_priority reservedAccess .PBMT_PMA
      .User (.Physaddr a) w true) =
      some (.Ok ⟨.CannotSplit, 0⟩, s) := by
  unfold reservedAccess check_pma_with_pmp_priority pmaCheck
  sail_simp
  erw [read_pma, Option.bind_some, ram_match h]
  sail_simp
  simp only [walk_assert, Option.bind_some, show
      (override_PMA (ramProfile .RsrvEventual).attributes .PBMT_PMA).readable = true from rfl, show
      (bne (override_PMA (ramProfile .RsrvEventual).attributes .PBMT_PMA).reservability
        Reservability.RsrvNone) = true from rfl, Bool.true_and,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, mag_pma_check, alignedP h,
      Bool.true_or]
  with_unfolding_all rfl

private theorem acquire_pp_check (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w) :
    reserveWalk pc s (pmpCheck (.Physaddr a) w reservedAccess .User) =
      some (none, s) := by
  unfold reservedAccess pmpCheck
  simp only [show (sys_pmp_count == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    forIn, forIn', IntRange.forIn']
  rw [IntRange.forIn'.loop]
  rw [dite_eq_left (by decide)]
  sail_simp
  erw [read_pmp, Option.bind_some]
  sail_simp
  erw [pmp_match h, walk_pure, Option.bind_some]
  with_unfolding_all rfl

private theorem reservedRead : read_kind_of_flags true false true =
    pure .Read_RISCV_reserved_acquire := rfl

private theorem acquire_checked_read
    (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w) :
    reserveWalk pc s (checked_mem_read reservedAccess .PBMT_PMA .User (.Physaddr a) w
      true false true false) = some (.Ok ((readLE s.mem a w).truncate (8 * w), ()), s) := by
  unfold checked_mem_read
  sail_simp
  erw [acquire_pm_check pc s h, Option.bind_some]
  unfold reservedAccess
  one_chunk a reservedRead
  erw [acquire_pp_check pc s h, Option.bind_some]
  sail_simp
  erw [mmio_read_off pc s h, Option.bind_some]
  sail_simp
  rcases h.width with rfl | rfl | rfl | rfl <;>
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros,
      default_meta, BitVec.truncate]

private theorem acquire_load_mem (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w) :
    reserveWalk pc s (mem_read reservedAccess .PBMT_PMA (.Physaddr a) w true false true) =
      some (.Ok ((readLE s.mem a w).truncate (8 * w)), s) := by
  unfold mem_read mem_read_priv mem_read_priv_meta
  sail_simp
  walk_as_user
  erw [acquire_checked_read pc s h, Option.bind_some]
  rfl

private theorem acquire_translate_read
    (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w) :
    reserveWalk pc s (translate_and_read_value (.Virtaddr a) w reservedAccess true false true) =
      some (.Ok (.Physaddr a, (readLE s.mem a w).truncate (8 * w)), s) := by
  unfold translate_and_read_value
  erw [walk_bind, acquire_flat_load, Option.bind_some]
  simp only [walk_bind, acquire_load_mem _ _ h, Option.bind_some, walk_pure]
private theorem acquire_read_addr (pc : Word) (s : State) {a : Word} {w : Nat} (h : Ordinary a w) :
    reserveWalk pc s (vmem_read_addr (.Virtaddr a) w reservedAccess true false true) =
      some (.Ok ((readLE s.mem a w).truncate (8 * w)), s) := by
  unfold vmem_read_addr
  simp only [alignedV h, bits_of_virtaddr, page a w h]
  sail_simp
  walk_as_user
  erw [bare, Option.bind_some]
  sail_simp
  simp only [gt_iff_lt, lt_self_iff_false, decide_false, Bool.and_false, Bool.false_eq_true,
    ↓dreduceIte, Int.toNat_natCast, Nat.sub_zero, BitVec.truncate_eq_setWidth]
  erw [acquire_translate_read pc s h, Option.bind_some]
  sail_simp
  rcases h.width with rfl | rfl | rfl | rfl <;>
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.truncate,
      walk_assert, Functions.load_reservation, walk_pure]

private theorem acquire_data_addr (pc : Word) (s : State) (a : regidx) (off : Word) (w : Nat) :
    reserveWalk pc s (get_transformed_data_addr a off reservedAccess w) =
      some (.Ext_DataAddr_OK (.Virtaddr (reg s.regs (regNo a) + off)), s) := by
  unfold get_transformed_data_addr ext_data_get_addr
  simp only [walk_bind, walk_read, Option.bind_some, walk_pure, acquire_pm_load]

private theorem acquire_read_vmem (pc : Word) (s : State) (a : regidx) (off : Word) (w : Nat)
    (h : Ordinary (reg s.regs (regNo a) + off) w) :
    reserveWalk pc s (vmem_read a off w reservedAccess true false true) =
      some (.Ok ((readLE s.mem (reg s.regs (regNo a) + off) w).truncate (8 * w)), s) := by
  unfold vmem_read
  sail_simp
  erw [acquire_data_addr pc s a off w, Option.bind_some]
  sail_simp
  erw [acquire_read_addr pc s h, Option.bind_some]
  rfl


/-- In this pinned Sail target the LR hook has no data effect or
hidden reservation state. No store-conditional is admitted. -/
theorem reservation_hook (addr : Word) :
    Functions.load_reservation addr 8 = pure () := rfl

private theorem acquired (pc : Word) (s : State) (a d : regidx)
    (h : Ordinary (reg s.regs (regNo a)) 8) :
    reserveWalk pc s (execute_LOADRES true false a 8 d) =
      some (RETIRE_SUCCESS, { s with
        regs := put s.regs (regNo d) (readLE s.mem (reg s.regs (regNo a)) 8) }) := by
  unfold execute_LOADRES
  simp only [fitsWidth h, walk_bind, walk_assert, Option.bind_some, Bool.true_and]
  have fit : Ordinary (reg s.regs (regNo a) + zeros (n := 64)) 8 := by simpa [zeros] using h
  erw [acquire_read_vmem pc s a _ 8 fit, Option.bind_some]
  simp only [walk_bind, walk_write, Option.bind_some, walk_pure, zeros]
  erw [show BitVec.zero 64 = 0 from rfl, BitVec.add_zero]
  rw [show ∀ v : Word, sign_extend (m := 64) (v.truncate (8 * 8)) = v from by
    intro v
    change (v.truncate 64).signExtend 64 = v
    bv_decide]

/-- On the ordinary replay platform the identical LR access fails the
physical memory attributes check, even at an aligned RAM address. -/
theorem ordinary_rejects_lr (pc : Word) (s : State) {a : Word} (h : Ordinary a 8) :
    ramWalk pc s (pmaCheck (.Physaddr a) 8 (.LoadReserved (true, false, .Data))
      .PBMT_PMA true) = some (.Err (.E_Load_Access_Fault ()), s) := by
  unfold pmaCheck
  sail_simp
  erw [read_pma, Option.bind_some, ram_match h]
  sail_simp
  with_unfolding_all rfl

/-- The ordinary gate never promotes a reserved access to an ordinary
load or to a register-only operation. -/
theorem isolated (a d : regidx) :
    normalize (.LOADRES (true, false, a, 8, d)) = none ∧
    registerOnly (.lrDaq (regNo d) (regNo a)) = false := ⟨rfl, rfl⟩

/-- This separate walk checks the complete Sail decode and executes
only LR.D.AQ. It sees a single memory snapshot with no other hart. -/
noncomputable def acquireStep (policy : Reservability) (observed : Memory)
    (w : Nat) (s : State) : Option (ExecutionResult × State) := do
  let raw ← readOnly (ext_decode (BitVec.ofNat 32 w))
  match raw with
  | .LOADRES (true, false, _, 8, _) =>
    interpret policy true s.pc { s with mem := observed, pc := s.pc + 4 }
      (LeanRV64D.Functions.execute raw)
  | _ => none

/-- For every admitted atomic opcode, Sail retires the exact acquire
instruction with the same PC, integer register file and memory on
reservable RAM when the executing hart alone owns the snapshot. -/
theorem acquire_agrees {p : Permissions} {policy : Reservability}
    {observed : Memory} {w : Nat} {op : Instruction} (s : State)
    (ramOK : UserRAM p) (reservable : policy = .RsrvEventual)
    (singleHart : observed = s.mem)
    (opcode : w % 128 = 0x2f) (dec : decode32 w = some op)
    (access : Allowed p s.regs op) :
    acquireStep policy observed w s =
      some (RETIRE_SUCCESS, BtcLean.Impl.Btcd.RiscV.execute op 4 s) := by
  obtain ⟨rs, rd, src, dst, rfl, rfl⟩ := atomic_only opcode dec
  subst policy observed
  have data : Ordinary (reg s.regs rs) 8 :=
    ordinary_access ramOK access (Or.inl rfl) (by decide)
  unfold acquireStep
  rw [decodeAcquire _ _ src dst]
  have source : regNo (.Regidx (BitVec.ofNat 5 rs)) = rs := by
    simp [regNo, src]
  have target : regNo (.Regidx (BitVec.ofNat 5 rd)) = rd := by
    simp [regNo, dst]
  rw [← source] at data
  have effect := acquired s.pc { s with pc := s.pc + 4 }
    (.Regidx (BitVec.ofNat 5 rs)) (.Regidx (BitVec.ofNat 5 rd)) data
  rw [source, target] at effect
  exact effect

/-- The measured four bytes at the cache access produce precisely
the checked x10 to x5 state transition under the reservable profile. -/
theorem writer_load {p : Permissions} {policy : Reservability}
    {observed : Memory} (s : State)
    (ramOK : UserRAM p) (reservable : policy = .RsrvEventual)
    (singleHart : observed = s.mem) (access : DataAccess p.readable (reg s.regs 10) 8) :
    acquireStep policy observed (imageWord SpendImages.btcdRV64DoubleHashRaw 108 4) s =
      some (RETIRE_SUCCESS, { s with
        pc := s.pc + 4, regs := put s.regs 5 (readLE s.mem (reg s.regs 10) 8) }) := by
  rw [writer_acquire.1]
  exact acquire_agrees s ramOK reservable singleHart (by decide)
    (decode_acquire 10 5 (by decide) (by decide)) access

/-! ## Agreement at each instruction boundary -/

private noncomputable def shortStep (half : BitVec 16) (s : State) :
    Option (ExecutionResult × State) := do
  let raw ← readOnly (ext_decode_compressed half)
  let (out, mid) ← ramWalk s.pc { s with pc := s.pc + 2 } (LeanRV64D.Functions.execute raw)
  match out with
  | .ExecuteAs expanded => ramWalk s.pc mid (LeanRV64D.Functions.execute expanded)
  | _ => some (out, mid)

private theorem short_effects {half : BitVec 16} {op : Instruction} (s : State)
    (dec : compressed half = some op) (data : OrdinaryData s.regs op)
    (even : (BtcLean.Impl.Btcd.RiscV.execute op 2 s).pc.toNat % 2 = 0) :
    shortStep half s = some (RETIRE_SUCCESS, BtcLean.Impl.Btcd.RiscV.execute op 2 s) := by
  unfold compressed at dec
  unfold shortStep
  cases h : readOnly (ext_decode_compressed half) with
  | none => simp [h] at dec
  | some raw =>
    simp only [h, bind, Option.bind] at dec ⊢
    cases ex : readOnly (LeanRV64D.Functions.execute raw) with
    | none => simp [ex] at dec
    | some result =>
      simp only [ex] at dec
      rw [enable_ram (readonly_walk _ _ ex)]
      cases result <;> simp only at dec ⊢ <;> try contradiction
      case ExecuteAs expanded =>
        exact execute_effects expanded op 2 s dec data (low_zero even)
      case Retire_Success u =>
        split at dec
        · cases Option.some.inj dec
          cases u
          rfl
        · contradiction

/-- Fetch with Sail's width test and decoder. A compressed ExecuteAs
runs the expanded operation with the original two-byte fallthrough.
An unsupported operation, effect or missing byte fails this replay. -/
noncomputable def sailStep (code : Array (BitVec 8)) (off : Nat) (s : State) :
    Option (ExecutionResult × State) := do
  let lo ← code[off]?
  let hi ← code[off + 1]?
  let half := hi ++ lo
  if LeanRV64D.Functions.isRVC half then return ← shortStep half s
  let a ← code[off + 2]?
  let b ← code[off + 3]?
  let raw ← readOnly (ext_decode (b ++ a ++ half))
  ramWalk s.pc { s with pc := s.pc + 4 } (LeanRV64D.Functions.execute raw)

/-- A decoded instruction with an aligned successor and ordinary data
accesses retires with the exact state of the local interpreter. -/
theorem sailStep_agrees {code : Array (BitVec 8)} {off n : Nat} {op : Instruction}
    (s : State) (dec : sailAt code off = some (op, n)) (data : OrdinaryData s.regs op)
    (even : (BtcLean.Impl.Btcd.RiscV.execute op n s).pc.toNat % 2 = 0) :
    sailStep code off s = some (RETIRE_SUCCESS, BtcLean.Impl.Btcd.RiscV.execute op n s) := by
  unfold sailAt at dec
  unfold sailStep
  cases lo : code[off]? <;> simp only [lo, bind, Option.bind] at dec ⊢ <;> try contradiction
  cases hi : code[off + 1]? <;> simp only [hi] at dec ⊢ <;> try contradiction
  split at dec <;> rename_i width <;> simp only [width, ↓reduceIte, Bool.false_eq_true] at *
  · split at dec
    · contradiction
    · rename_i localOp h
      cases Option.some.inj dec
      exact short_effects s h data even
  · cases a : code[off + 2]? <;> simp only [a] at dec ⊢ <;> try contradiction
    cases b : code[off + 3]? <;> simp only [b] at dec ⊢ <;> try contradiction
    split at dec
    · contradiction
    · rename_i raw h
      rw [h]
      dsimp only at dec
      split at dec
      · contradiction
      · rename_i localOp agree
        cases Option.some.inj dec
        exact execute_effects raw _ 4 s agree data (low_zero even)

/-- Where the Sail decoder gives a register or control instruction
and the successor is aligned, the actual Sail execution retires with
the same PC, all the same registers and unchanged memory. -/
theorem sailStep_register {code : Array (BitVec 8)} {off n : Nat} {op : Instruction}
    (s : State) (dec : sailAt code off = some (op, n)) (kind : registerOnly op)
    (even : (BtcLean.Impl.Btcd.RiscV.execute op n s).pc.toNat % 2 = 0) :
    sailStep code off s = some (RETIRE_SUCCESS, BtcLean.Impl.Btcd.RiscV.execute op n s) := by
  apply sailStep_agrees s dec _ even
  let p : Permissions := ⟨fun _ => False, fun _ => False, fun _ => False, by simp⟩
  refine ⟨p, by simp [UserRAM, p], ?_⟩
  cases op <;> trivial

/-- One advance in the decoder's linear enumeration of a symbol.
The machine can branch between these boundaries at run time. -/
def NextBoundary (code : Array (BitVec 8)) (i j : Nat) : Prop :=
  ∃ op n, decodeAt code i = some (op, n) ∧ j = i + n

private theorem agree_at {code : Array (BitVec 8)} {off count n : Nat} {op : Instruction}
    (stream : agrees code 0 count = true)
    (boundary : Relation.ReflTransGen (NextBoundary code) 0 off)
    (dec : decodeAt code off = some (op, n)) :
    sailAt code off = some (op, n) := by
  have suffix : ∃ k, agrees code off k = true := by
    clear dec
    induction boundary with
    | refl => exact ⟨_, stream⟩
    | tail _ move ih =>
      obtain ⟨op, n, h, rfl⟩ := move
      obtain ⟨k, ok⟩ := ih
      cases k with
      | zero =>
        have := (decodeAt_bounds h)
        simp only [agrees, decide_eq_true_eq] at ok
        omega
      | succ k =>
        simp only [agrees, h, Bool.and_eq_true] at ok
        exact ⟨_, ok.2⟩
  obtain ⟨k, ok⟩ := suffix
  cases k with
  | zero =>
    have := decodeAt_bounds dec
    simp only [agrees, decide_eq_true_eq] at ok
    omega
  | succ k =>
    simp only [agrees, dec, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1

/-- At any register or control instruction boundary in an agreed stream,
the machine and Sail retire with the same PC, registers and memory.
All initial register values and symbol addresses are arbitrary.
The successor must be halfword aligned. -/
theorem register_step {code : Array (BitVec 8)} {off count n : Nat} {op : Instruction}
    {base : Word} {m : Memory} (r : Nat → Word)
    (mapped : Text.Mapped base code m) (fits : code.size ≤ 2 ^ 64)
    (stream : agrees code 0 count = true)
    (boundary : Relation.ReflTransGen (NextBoundary code) 0 off)
    (dec : decodeAt code off = some (op, n)) (kind : registerOnly op) :
    let s : State := ⟨base + BitVec.ofNat 64 off, r, m⟩
    let t := BtcLean.Impl.Btcd.RiscV.execute op n s
    t.pc.toNat % 2 = 0 →
      step s = some t ∧ sailStep code off s = some (RETIRE_SUCCESS, t) := by
  intro s t even
  exact ⟨step_of_decodeAt mapped fits dec r,
    sailStep_register s (agree_at stream boundary dec) kind even⟩

/-- At a linear boundary in an agreed stream of mapped bytes, an allowed
operation with aligned PCs is a checked local step. Sail retires it with
the same registers, PC and memory in the flat RAM configuration. -/
theorem checked_step {code : Array (BitVec 8)} {off count n : Nat} {op : Instruction}
    {base : Word} {m : Memory} {p : Permissions} (r : Nat → Word)
    (mapped : Text.Mapped base code m) (ex : Span p.executable base code.size)
    (stream : agrees code 0 count = true)
    (boundary : Relation.ReflTransGen (NextBoundary code) 0 off)
    (dec : decodeAt code off = some (op, n)) (ramOK : UserRAM p)
    (data : Allowed p r op) (even : (base + BitVec.ofNat 64 off).toNat % 2 = 0) :
    let s : State := ⟨base + BitVec.ofNat 64 off, r, m⟩
    let t := BtcLean.Impl.Btcd.RiscV.execute op n s
    t.pc.toNat % 2 = 0 →
      CheckedStep p s t ∧ sailStep code off s = some (RETIRE_SUCCESS, t) := by
  intro s t next
  exact ⟨checked_of_decodeAt mapped ex even dec data,
    sailStep_agrees s (agree_at stream boundary dec) ⟨p, ramOK, data⟩ next⟩

private def countRegisters (bs : List (BitVec 8)) : Nat → Option Nat
  | 0 => if bs.isEmpty then some 0 else none
  | k + 1 => do
    let (op, n) ← decodeAt (bs.take 4).toArray 0
    let rest ← countRegisters (bs.drop n) k
    return if registerOnly op then rest + 1 else rest

set_option maxRecDepth 16384 in
/-- Exactly 495 of the 835 decoded instructions in the fourteen symbols
operate on registers and control flow alone. -/
theorem register_counts :
    countRegisters btcdRV64.toList 50 = some 43 ∧
    countRegisters coreRV64.toList 41 = some 30 ∧
    countRegisters btcdRV64Scan.toList 52 = some 22 ∧
    countRegisters btcdRV64Next.toList 336 = some 218 ∧
    countRegisters coreRV64GetOp.toList 185 = some 103 ∧
    countRegisters coreRV64SigOps.toList 86 = some 52 ∧
    countRegisters btcdRV64GCWriteBarrier2Trampoline.toList 2 = some 2 ∧
    countRegisters btcdRV64GCWriteBarrier3Trampoline.toList 2 = some 2 ∧
    countRegisters btcdRV64ConcatString4Trampoline.toList 2 = some 2 ∧
    countRegisters btcdRV64ConvTTrampoline.toList 2 = some 2 ∧
    countRegisters btcdRV64GCWriteBarrier2.toList 2 = some 2 ∧
    countRegisters btcdRV64GCWriteBarrier3.toList 2 = some 2 ∧
    countRegisters btcdRV64GCWriteBarrier.toList 72 = some 14 ∧
    countRegisters btcdRV64WBFlushABI.toList 1 = some 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.guard_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.memset_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.word_shifts_agree
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.output_count_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.word_control_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.checker_dispatch_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.signature_growth_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.eval_dispatch_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.decodeAcquire
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.reservation_hook
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ordinary_rejects_lr
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.isolated
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.acquire_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.writer_load
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ram_programmable
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_effects
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.sailStep_agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.checked_step
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.register_effects
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.sailStep_register
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.register_step
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.register_counts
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
