import BtcLean.Impl.ISA.RV64.CoreEvalMultiThrow
import BtcLean.Impl.ISA.RV64.CoreEvalOpcodeThrows
import BtcLean.Impl.ISA.RV64.CoreEvalPickThrow
import BtcLean.Impl.ISA.RV64.CoreEvalTapscript
import BtcLean.Impl.ISA.Spend.ReadsNumber

/-!
  # An opcode for all operands on RV64

  Checked claims:
  * `ecdsaNumber`: before tapscript the handler of an opcode has the result
    of the reference for all operands. It needs the proof that leaves out
    numbers that are too long, and for an opcode that reads a number the
    proof for these numbers.
  * `tapNumber`: in one call of a tapscript the same holds for all opcodes
    if it holds for the three signature opcodes.
  * `stackNumbers`: OP_PICK, OP_ROLL, OP_CHECKMULTISIG and
    OP_CHECKMULTISIGVERIFY have the second proof, and the opcodes that read
    no number do not need it.
  * All need `Throwing`, the assumption about the C++ exception runtime.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (ReadsNumber Signing Special handle_checkSigAdd_ne handle_ne_number)
open BtcLean.Script (Context Opcode SpendContext)
open BtcLean.Secp256k1 (Point)
open CoreSpend hiding Linked

private instance : DecidablePred ReadsNumber := fun o => by
  cases o <;> unfold ReadsNumber <;> infer_instance

private instance : DecidablePred Signing := fun o => by
  cases o <;> unfold Signing <;> infer_instance

private instance : DecidablePred Special := fun o => by
  cases o <;> unfold Special <;> infer_instance

/-- An opcode that reads a number works on the main stack only and checks no
signature, except for OP_CHECKSIGADD. -/
private theorem readers : ∀ n < 256, ReadsNumber (Opcode.ofByte (.ofNat n)) →
    UInt8.ofNat n ∈ signingOpcodes ∨ ¬Special (Opcode.ofByte (.ofNat n)) ∧
      ¬Signing (Opcode.ofByte (.ofNat n)) := by
  decide +kernel

/-- Only three opcodes are signature opcodes. -/
private theorem signers : ∀ n < 256, Signing (Opcode.ofByte (.ofNat n)) →
    UInt8.ofNat n ∈ signingOpcodes := by
  decide +kernel

/-- If the opcode `op` reads a number and is no signature opcode, then it
has a proof for a number that is too long. -/
def LongNumber (op : UInt8) : Prop :=
  ReadsNumber (Opcode.ofByte op) → op ∉ signingOpcodes → StackThrows op

/-- The opcodes with a proof in the modules above. -/
private theorem stackThrows {op : UInt8} (listed : op ∈ [0x79, 0x7a, 0xae, 0xaf]) :
    StackThrows op := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact pickThrows
  · exact rollThrows
  · exact Multi.multisigThrows false
  · exact Multi.multisigThrows true

/-- These opcodes and all that read no number have the second proof. -/
theorem stackNumbers {op : UInt8}
    (known : op ∈ [0x79, 0x7a, 0xae, 0xaf] ∨ ¬ReadsNumber (Opcode.ofByte op)) :
    LongNumber op :=
  fun reads _ => stackThrows (known.resolve_right (not_not_intro reads))

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell table tx cache : Word} {E : EvalCall} {ctx : SpendContext}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {mine : List (Word × Nat)} {cost cost' : Nat} {op : UInt8} {long : Prop}

/-- Every opcode except the signature opcodes fails like the reference on a
number that is too long. -/
theorem commonThrows (throwing : Throwing p H F lib S base)
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (other : op ∉ signingOpcodes) (throws : LongNumber op) :
    OpcodeThrows p H lib S base start E c mine 3 op := by
  have reader := readers op.toNat op.toNat_lt
  have signer := signers op.toNat op.toNat_lt
  rw [UInt8.ofNat_toNat] at reader signer
  rcases Classical.em (ReadsNumber (Opcode.ofByte op)) with reads | reads
  · obtain ⟨plain, unsigned⟩ := (reader reads).resolve_left other
    exact StackThrows.opcode (throws reads other) plain unsigned throwing around
  · exact OpcodeThrows.of_ne fun _ _ _ =>
      handle_ne_number (fun signing => absurd (signer signing) other) reads

/-- Before tapscript every opcode does. -/
theorem ecdsaThrows (throwing : Throwing p H F lib S base)
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (old : c.sigVersion.isPreTapscript = true) (throws : LongNumber op) :
    OpcodeThrows p H lib S base start E c mine 3 op := by
  by_cases signing : op ∈ signingOpcodes
  · simp only [signingOpcodes, List.mem_cons, List.not_mem_nil, or_false] at signing
    rcases signing with rfl | rfl | rfl
    · exact OpcodeThrows.of_ne fun _ _ _ => handle_ne_number (fun _ => old) (by exact id)
    · exact OpcodeThrows.of_ne fun _ _ _ => handle_ne_number (fun _ => old) (by exact id)
    · exact OpcodeThrows.of_ne fun _ _ _ => handle_checkSigAdd_ne old
  · exact commonThrows throwing around signing throws

/-- Before tapscript the handler has the result of the reference for all
operands. -/
theorem ecdsaNumber (throwing : Throwing p H F lib S base)
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (old : c.sigVersion.isPreTapscript = true) (runs : EcdsaRuns cost op)
    (throws : LongNumber op) (enough : 3 ≤ cost) :
    OpcodeRunIf long p H lib S base start E c mine cost op :=
  OpcodeRunIf.whole (runs old around) ((ecdsaThrows throwing around old throws).more enough)

/-- In one call of a tapscript the three signature opcodes need a proof of
their own. -/
theorem tapNumber (throwing : Throwing p H F lib S base)
    (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (common : op ∉ signingOpcodes → OpcodeRuns cost op) (throws : LongNumber op)
    (enough : 3 ≤ cost)
    (signing : ∀ op ∈ signingOpcodes, OpcodeRunIf long p H lib S base start E c mine cost' op) :
    OpcodeRunIf long p H lib S base start E c mine (max cost cost') op := by
  by_cases mem : op ∈ signingOpcodes
  · exact OpcodeRunIf.more (signing op mem) (Nat.le_max_right _ _)
  · exact OpcodeRunIf.more (OpcodeRunIf.whole (OpcodeRuns.run (common mem) around)
      ((commonThrows throwing around mem throws).more enough)) (Nat.le_max_left _ _)

end BtcLean.Impl.ISA.RV64.CoreEval
