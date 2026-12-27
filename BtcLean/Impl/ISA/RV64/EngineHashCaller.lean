import BtcLean.Impl.ISA.RV64.EngineProgramCaller

/-!
  # The cached hashes that the caller of NewEngine passes on RV64

  btcd computes the hashes of a transaction once and passes them for every input. It passes nil
  for a transaction without a witness, and it leaves out the hashes for version zero if all
  inputs are Taproot outputs. So a spend asks only for the hashes that it can use.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Script

/-- The output script or the redeem script is a witness program of the version `ver`. -/
def HasProgram (sig pk : List UInt8) (ver : Nat) : Prop :=
  ∃ program, witnessProgram? pk = some (ver, program) ∨
    isPayToScriptHash pk = true ∧
      witnessProgram? (FinalToken.last sig).data = some (ver, program)

/-- The hashes at the address in the register x17. -/
structure HashCaller (p : Permissions) (I : Word → Prop) (m : Memory) (r : Nat → Word)
    (flags : Script.Flags) (sig pk : List UInt8) (body : TxBody) : Prop where
  /-- The address is not nil for a witness program. -/
  present : flags.witness = true → ∀ ver, HasProgram sig pk ver → r 17 ≠ 0
  /-- For version zero the hashes belong to the transaction. -/
  hashes : flags.witness = true → HasProgram sig pk 0 → CachedHashes (Seen p I) m (r 17) body

end BtcLean.Impl.ISA.RV64.NewEngine
