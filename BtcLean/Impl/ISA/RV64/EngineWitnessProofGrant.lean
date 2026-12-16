import BtcLean.Impl.ISA.RV64.EngineWitnessProofReply

/-!
  # The reached RV64 verification response

  Checked claims:
  * The Boolean depends only on the incoming key, DER and digest.
  * The current link and every older word survive the scoped response.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- A modeled service result with the actual caller link and stack.
The private scratch choice is independent of each earlier response. -/
structure ProofGrant (scratch : Memory) (g s : State) : Prop where
  /-- This service runs on the reached input. -/
  reply : proofReply scratch g = some s
  /-- Control resumes after the linked crypto call. -/
  pc : s.pc = btcdRV64VerifySigCheckBase + 106
  /-- The caller's stack pointer and goroutine survive. -/
  caller : s.regs 2 = cryptoSP ∧ s.regs 27 = 0x6000
  /-- The returned bit evaluates the actual argument bytes. -/
  bit : s.regs 10 = parseBit (proofVerdict g)
  /-- The immediate caller's link lies below the first argument spill. -/
  saved : readLE s.mem cryptoSP 8 = readLE g.mem cryptoSP 8
  /-- All other writes stay inside the scratch and spill area. -/
  frame : Framed g.mem s.mem 0x7000 (proofScratch + 80)

private theorem resumeMem (s : State) (x : Word) (m : Memory) : (resume s x m).mem = m :=
  rfl

/-- Every admitted lower stack yields the same observed return and
retains the next return address. -/
theorem ProofRequest.grantOf {msgBytes : List UInt8}
    (request : ProofRequest signature key g msgBytes) (scratch : Memory)
    (accepted : proofReply scratch g =
      some (resume g (parseBit (proofVerdict g)) (proofEffect scratch g))) :
    ∃ s, ProofGrant scratch g s := by
  obtain ⟨saved, frame⟩ := proofEffect_frame scratch request.caller.1
  refine ⟨_, accepted, request.link, request.caller, ?_, ?_, ?_⟩
  · generalize parseBit (proofVerdict g) = bit
    rfl
  · rw [resumeMem]
    exact saved
  rw [resumeMem]
  exact frame

/-- Every admitted lower stack yields the same observed return and
retains the next return address. -/
theorem ProofRequest.grant (request : ProofRequest signature key g) (scratch : Memory) :
    ∃ s, ProofGrant scratch g s :=
  request.grantOf scratch (request.accept scratch)

/-- All protected code, arguments and script storage survive the response. -/
theorem ProofGrant.kept (grant : ProofGrant scratch g s) :
    Core.Heap.Preserved live old 296 g.mem s.mem :=
  fun _ _ held safe => grant.frame _ _ (outside (by decide) (by decide) held safe)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
