import BtcLean.Impl.ISA.RV64.CoreEvalArithmetic
import BtcLean.Impl.ISA.RV64.CoreEvalDropRun
import BtcLean.Impl.ISA.RV64.CoreEvalDup
import BtcLean.Impl.ISA.RV64.CoreEvalEqual
import BtcLean.Impl.ISA.RV64.CoreEvalFromAlt
import BtcLean.Impl.ISA.RV64.CoreEvalIf
import BtcLean.Impl.ISA.RV64.CoreEvalIfDupRun
import BtcLean.Impl.ISA.RV64.CoreEvalMoveRun
import BtcLean.Impl.ISA.RV64.CoreEvalMultiRun
import BtcLean.Impl.ISA.RV64.CoreEvalNipRun
import BtcLean.Impl.ISA.RV64.CoreEvalOverRun
import BtcLean.Impl.ISA.RV64.CoreEvalPickRun
import BtcLean.Impl.ISA.RV64.CoreEvalRollRun
import BtcLean.Impl.ISA.RV64.CoreEvalSeparator
import BtcLean.Impl.ISA.RV64.CoreEvalSigAdd
import BtcLean.Impl.ISA.RV64.CoreEvalSimple
import BtcLean.Impl.ISA.RV64.CoreEvalSpendOpcodes
import BtcLean.Impl.ISA.RV64.CoreEvalThreeDupRun
import BtcLean.Impl.ISA.RV64.CoreEvalToAlt
import BtcLean.Impl.ISA.RV64.CoreEvalTuckRun
import BtcLean.Impl.ISA.RV64.CoreEvalTwoDupRun
import BtcLean.Impl.ISA.RV64.CoreEvalTwoOverRun
import BtcLean.Impl.ISA.RV64.CoreEvalTwoRotRun
import BtcLean.Impl.ISA.RV64.CoreEvalVerifyRun

/-!
  # Every opcode has a proof on RV64

  This module collects the proofs of the handlers. With it, a theorem about
  EvalScript needs no condition on the opcodes of the script.

  Checked claims:
  * `commonRuns`: the handler of each byte has the result of the reference
    in every signature version, except for OP_CHECKSIG, OP_CHECKSIGVERIFY
    and OP_CHECKSIGADD. A number operand that is too long is excluded,
    because Core reports it with a C++ exception.
  * `everyRuns`: before tapscript the same holds for all of the 256 bytes.
  * `tapRuns`: proofs for the three signature opcodes in one call are enough
    for all opcodes of a tapscript.
  * One of these handlers makes at most 402 requests for storage.
    OP_CHECKMULTISIG needs the most.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (Signing Special)
open CoreSpend hiding Linked
open BtcLean.Script (Context Opcode SpendContext)
open BtcLean.Secp256k1 (Point)

set_option maxRecDepth 65536

variable {op : UInt8}

/-- The opcodes that move or copy elements of the main stack, and
OP_VERIFY. -/
private def moveBytes : List UInt8 :=
  [0x69, 0x6d, 0x6e, 0x6f, 0x70, 0x71, 0x72, 0x73, 0x75, 0x76, 0x77, 0x78, 0x79, 0x7a, 0x7b, 0x7c,
    0x7d]

/-- The opcodes for conditionals and the alternative stack, and the others
with a handler of their own. -/
private def ownBytes : List UInt8 :=
  [0x61, 0x63, 0x64, 0x67, 0x68, 0x6a, 0x6b, 0x6c, 0x87, 0x88, 0xab, 0xae, 0xaf]

/-- OP_CHECKSIG, OP_CHECKSIGVERIFY and OP_CHECKSIGADD. A tapscript checks a
Schnorr signature with them, the older versions an ECDSA signature. -/
def signingOpcodes : List UInt8 := [0xac, 0xad, 0xba]

/-- Each byte is in one of the groups. -/
private theorem groups : ∀ n < 256,
    UInt8.ofNat n ∈ signingOpcodes ∨ n ≤ 0x4e ∨ UInt8.ofNat n ∈ arithmeticOpcodes ∨
      UInt8.ofNat n ∈ dataOpcodes ∨ UInt8.ofNat n ∈ moveBytes ∨ UInt8.ofNat n ∈ ownBytes ∨
      Opcode.ofByte (.ofNat n) = .invalid ∨ Opcode.ofByte (.ofNat n) = .verIf ∨
      Opcode.ofByte (.ofNat n) = .upgradableNop ∨
      (Opcode.ofByte (.ofNat n)).isDisabled = true := by
  decide +kernel

/-- The handler of a disabled opcode is never reached. -/
private theorem disabledRuns (off : (Opcode.ofByte op).isDisabled = true) : OpcodeRuns 0 op := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    _ at_ _ _
  exact absurd (off.symm.trans at_.enabled) (by decide)

private theorem moveRuns (listed : op ∈ moveBytes) : OpcodeRuns 9 op := by
  simp only [moveBytes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact OpcodeRuns.more (StackRuns.opcode id verifyRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id twoDropRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id twoDupRuns) (by decide)
  · exact StackRuns.opcode id threeDupRuns
  · exact OpcodeRuns.more (StackRuns.opcode id twoOverRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id twoRotRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id twoSwapRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id ifDupRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id dropRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id dupRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id nipRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id overRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id pickRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id rollRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id rotRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id swapRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id tuckRuns) (by decide)

private theorem ownRuns (listed : op ∈ ownBytes) : OpcodeRuns 402 op := by
  simp only [ownBytes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OpcodeRuns.more nopRuns (by decide)
  · exact OpcodeRuns.more (ifRuns (.inl rfl)) (by decide)
  · exact OpcodeRuns.more (ifRuns (.inr rfl)) (by decide)
  · exact OpcodeRuns.more elseRuns (by decide)
  · exact OpcodeRuns.more endIfRuns (by decide)
  · exact OpcodeRuns.more returnRuns (by decide)
  · exact OpcodeRuns.more toAltRuns (by decide)
  · exact OpcodeRuns.more fromAltRuns (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id equalRuns) (by decide)
  · exact OpcodeRuns.more (StackRuns.opcode id equalVerifyRuns) (by decide)
  · exact OpcodeRuns.more separatorRuns (by decide)
  · exact StackRuns.opcode id (Multi.multisigRuns false)
  · exact StackRuns.opcode id (Multi.multisigRuns true)

/-- The pushes keep the contract in the short form. -/
private theorem push_plain : ∀ n ≤ 0x4e, ¬Special (Opcode.ofByte (.ofNat n)) ∧
    ¬Signing (Opcode.ofByte (.ofNat n)) := by
  intro n le
  interval_cases n <;> exact ⟨id, id⟩

/-- The handler of every other opcode has the result of the reference in all
signature versions and makes at most 402 requests for storage. -/
theorem commonRuns (other : op ∉ signingOpcodes) : OpcodeRuns 402 op := by
  have group := groups op.toNat op.toNat_lt
  have plain := push_plain op.toNat
  rw [UInt8.ofNat_toNat] at group plain
  rcases group.resolve_left other with push | number | data | move | own | none | none | none | off
  · exact @OpcodeRuns.more _ 402 _ (StackRuns.opcode (plain push).1 (pushRuns push) (plain push).2)
      (by decide)
  · exact @OpcodeRuns.more _ 402 _ (arithmeticRuns number) (by decide)
  · exact @OpcodeRuns.more _ 402 _ (dataRuns data) (by decide)
  · exact @OpcodeRuns.more _ 402 _ (moveRuns move) (by decide)
  · exact @ownRuns op own
  · exact @OpcodeRuns.more _ 402 _ (invalidRuns none) (by decide)
  · exact @OpcodeRuns.more _ 402 _ (verIfRuns none) (by decide)
  · exact @OpcodeRuns.more _ 402 _ (upgradableNopRuns none) (by decide)
  · exact @OpcodeRuns.more _ 402 _ (disabledRuns off) (by decide)

/-- Before tapscript the handler of every opcode has the result of the
reference and makes at most 402 requests for storage. -/
theorem everyRuns (op : UInt8) : EcdsaRuns 402 op := by
  by_cases signing : op ∈ signingOpcodes
  · simp only [signingOpcodes, List.mem_cons, List.not_mem_nil, or_false] at signing
    rcases signing with rfl | rfl | rfl
    · exact EcdsaRuns.more (EcdsaStackRuns.opcode id checkSigRuns) (by decide)
    · exact EcdsaRuns.more (EcdsaStackRuns.opcode id checkSigVerifyRuns) (by decide)
    · exact EcdsaRuns.more sigAddRuns (by decide)
  · exact OpcodeRuns.ecdsa (commonRuns signing)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell table tx cache : Word} {E : EvalCall} {ctx : SpendContext}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {mine : List (Word × Nat)} {cost : Nat}

/-- In one call, for example of a tapscript, only the three signature
opcodes need a proof of their own. -/
theorem tapRuns (around : EvalAround p H lib S base start cell E table tx cache ctx c encode pair)
    (signing : ∀ op ∈ signingOpcodes, OpcodeRun p H lib S base start E c mine cost op)
    (op : UInt8) : OpcodeRun p H lib S base start E c mine (max 402 cost) op := by
  by_cases mem : op ∈ signingOpcodes
  · exact OpcodeRun.more (signing op mem) (Nat.le_max_right _ _)
  · exact OpcodeRun.more (OpcodeRuns.run (commonRuns mem) around) (Nat.le_max_left _ _)

end BtcLean.Impl.ISA.RV64.CoreEval
