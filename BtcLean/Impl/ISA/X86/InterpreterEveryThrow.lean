import BtcLean.Impl.ISA.Spend.ReadsNumber
import BtcLean.Impl.ISA.X86.InterpreterBinaryThrow
import BtcLean.Impl.ISA.X86.InterpreterEvery
import BtcLean.Impl.ISA.X86.InterpreterMultiThrow
import BtcLean.Impl.ISA.X86.InterpreterOpcodeThrows
import BtcLean.Impl.ISA.X86.InterpreterPickThrow
import BtcLean.Impl.ISA.X86.InterpreterTimelockThrow
import BtcLean.Impl.ISA.X86.InterpreterUnaryThrow
import BtcLean.Impl.ISA.X86.InterpreterWithinThrow

/-!
  # Every opcode for all operands on x86-64

  Checked claims:
  * `everyNumber`: before tapscript the handler of each of the 256 bytes has
    the result of the reference for all operands, with at most 402 requests
    for storage. A number that is too long is not excluded.
  * `tapNumber`: in one call of a tapscript the same holds for all opcodes
    if it holds for the three signature opcodes.
  * Both need `Throwing`, the assumption about the C++ exception runtime.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (ReadsNumber Signing Special handle_checkSigAdd_ne handle_ne_number)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context Opcode SpendContext)
open BtcLean.Secp256k1 (Point)

private instance : DecidablePred ReadsNumber := fun o => by
  cases o <;> unfold ReadsNumber <;> infer_instance

private instance : DecidablePred Signing := fun o => by
  cases o <;> unfold Signing <;> infer_instance

private instance : DecidablePred Special := fun o => by
  cases o <;> unfold Special <;> infer_instance

/-- The opcodes with numbers that have a handler of their own. -/
private def numberBytes : List UInt8 := [0x79, 0x7a, 0xa5, 0xae, 0xaf, 0xb1, 0xb2]

/-- Each opcode that reads a number is in one of the groups. -/
private theorem readers : ∀ n < 256, ReadsNumber (Opcode.ofByte (.ofNat n)) →
    UInt8.ofNat n ∈ signingOpcodes ∨ (UInt8.ofNat n ∈ unaryBytes ∨ UInt8.ofNat n ∈ binaryBytes ∨
      UInt8.ofNat n ∈ numberBytes) ∧ ¬Special (Opcode.ofByte (.ofNat n)) ∧
      ¬Signing (Opcode.ofByte (.ofNat n)) := by
  decide +kernel

/-- Only three opcodes are signature opcodes. -/
private theorem signers : ∀ n < 256, Signing (Opcode.ofByte (.ofNat n)) →
    UInt8.ofNat n ∈ signingOpcodes := by
  decide +kernel

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs table tx cache : Word} {E : EvalCall} {ctx : SpendContext}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {mine : List (Word × Nat)} {cost : Nat} {op : UInt8} {long : Prop}

/-- An opcode that reads a number, without the signature opcodes. -/
private theorem ownThrows (listed : op ∈ numberBytes) : StackThrows op := by
  simp only [numberBytes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pickThrows
  · exact rollThrows
  · exact withinThrows
  · exact Multi.multisigThrows false
  · exact Multi.multisigThrows true
  · exact checkLockTimeThrows
  · exact checkSequenceThrows

/-- Every opcode except the signature opcodes fails like the reference on a
number that is too long. -/
theorem commonThrows (throwing : Throwing p H F lib S base)
    (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (other : op ∉ signingOpcodes) :
    OpcodeThrows p H lib S base start fs E c mine 3 op := by
  have reader := readers op.toNat op.toNat_lt
  have signer := signers op.toNat op.toNat_lt
  rw [UInt8.ofNat_toNat] at reader signer
  rcases Classical.em (ReadsNumber (Opcode.ofByte op)) with reads | reads
  · obtain ⟨group, plain, unsigned⟩ := (reader reads).resolve_left other
    refine StackThrows.opcode ?_ plain unsigned throwing around
    rcases group with one | two | own
    · exact unaryThrows one
    · exact binaryThrows two
    · exact ownThrows own
  · exact OpcodeThrows.of_ne fun _ _ _ =>
      handle_ne_number (fun signing => absurd (signer signing) other) reads

/-- Before tapscript every opcode does. -/
theorem everyThrows (throwing : Throwing p H F lib S base)
    (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (old : c.sigVersion.isPreTapscript = true) (op : UInt8) :
    OpcodeThrows p H lib S base start fs E c mine 3 op := by
  by_cases signing : op ∈ signingOpcodes
  · simp only [signingOpcodes, List.mem_cons, List.not_mem_nil, or_false] at signing
    rcases signing with rfl | rfl | rfl
    · exact OpcodeThrows.of_ne fun _ _ _ => handle_ne_number (fun _ => old) (by exact id)
    · exact OpcodeThrows.of_ne fun _ _ _ => handle_ne_number (fun _ => old) (by exact id)
    · exact OpcodeThrows.of_ne fun _ _ _ => handle_checkSigAdd_ne old
  · exact commonThrows throwing around signing

/-- Before tapscript the handler of every opcode has the result of the
reference for all operands. -/
theorem everyNumber (throwing : Throwing p H F lib S base)
    (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (old : c.sigVersion.isPreTapscript = true) (op : UInt8) :
    OpcodeRunIf long p H lib S base start fs E c mine 402 op :=
  OpcodeRunIf.whole (everyRuns op old around)
    ((everyThrows throwing around old op).more (by decide))

/-- In one call of a tapscript the three signature opcodes need a proof of
their own. -/
theorem tapNumber (throwing : Throwing p H F lib S base)
    (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair)
    (signing : ∀ op ∈ signingOpcodes, OpcodeRunIf long p H lib S base start fs E c mine cost op)
    (op : UInt8) : OpcodeRunIf long p H lib S base start fs E c mine (max 402 cost) op := by
  by_cases mem : op ∈ signingOpcodes
  · exact OpcodeRunIf.more (signing op mem) (Nat.le_max_right _ _)
  · exact OpcodeRunIf.more (OpcodeRunIf.whole (OpcodeRuns.run (commonRuns mem) around)
      ((commonThrows throwing around mem).more (by decide))) (Nat.le_max_left _ _)

end BtcLean.Impl.ISA.X86.Interpreter
