import BtcLean.Impl.ISA.X86.EngineWitnessFlagLength
import BtcLean.Impl.ISA.X86.ExecuteDerReturn
import BtcLean.Impl.ISA.Spend.DerFlags

/-!
  # The x86-64 DERSIG decision on the actual pushed bytes

  The first two branches have already read the body length from
  the shortened parser slice. Here every content byte is loaded
  from that slice with its own checked access.

  Checked claims:
  * Every reached DERSIG length test continues to its matching
    failure block or the final LOW_S test.
  * The caller's saved link, stack and selected flags survive.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

/-- The reached length state and all subsequent byte checks lead to
the branch selected by the independent encoding classifier. -/
structure DerBranch (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature : Script.Token) (method : UInt8) (t u v z : State) : Prop where
  /-- The input's consensus flags require the strict encoding rule. -/
  enabled : flags.derSig = true
  /-- The prefix length and original payload belong to the same invocation. -/
  length : SignatureLength m flags i signature method t u v
  /-- The next checked instructions start exactly at the length decision. -/
  trace : CheckedTrace permissions v z
  /-- The selected branch preserves the checker's frame and flags. -/
  result : DerExit v.mem (v.regs 4) (v.regs 5) (v.regs 14) v.fsBase
    (v.regs 46) (v.regs 47) (v.regs 2)
    (DerFailure.classify signature.data) z

/-- Every path, including a length failure, reaches its linked DER branch. -/
theorem SignatureLength.branch
    (length : SignatureLength m flags i signature method t u v)
    (on : flags.derSig = true) :
    ∃ z, DerBranch m flags i signature method t u v z := by
  have pc := length.pc
  rw [List.length_dropLast] at pc
  by_cases short : signature.data.length - 1 < 8
  · rw [ite_eq_left short] at pc
    refine ⟨v, on, length, .refl, ?_⟩
    rw [DerFailure.classify, ite_eq_left short]
    exact ⟨pc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right short] at pc
  by_cases long : 72 < signature.data.length - 1
  · rw [ite_eq_left long] at pc
    refine ⟨v, on, length, .refl, ?_⟩
    rw [DerFailure.classify, ite_eq_right short, ite_eq_left long]
    exact ⟨pc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right long] at pc
  have bytes : DerInput permissions v.mem (v.regs 3) signature.data := by
    intro j hj
    have lt : j < signature.data.length := by omega
    refine ⟨length.bytes.2.1.field j 1 (by omega), ?_⟩
    rw [Btcd.RiscV.readByte, length.bytes.2.2.1 j lt]
    apply BitVec.eq_of_toNat_eq
    simp [word, DerFailure.value, List.getD, lt]
  have size := length.args.2.1
  rw [List.length_dropLast] at size
  obtain ⟨_, z, trace, out⟩ := checkDerBody (r := v.regs) (f := v.flags) (fs := v.fsBase)
    length.code.1 length.code.2.1 bytes (by omega) (by omega) size
  rw [← pc] at trace
  refine ⟨z, on, length, trace, ?_⟩
  rw [DerFailure.classify, ite_eq_right short, ite_eq_right long]
  exact out

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
