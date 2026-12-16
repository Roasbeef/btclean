import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSecondCall
import BtcLean.Impl.ISA.RV64.EngineWitnessShaReply

/-!
  # The RV64 driver uses the same one-shot SHA effect as HASH160

  Checked claims:
  * The measured second request passes the guard and bounds at its own caller.
  * The primitive stores a digest and three argument words, with arbitrary lower scratch.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- At the one-shot entry the saved goroutine guard permits the
192-byte frame, and x10 through x12 are still the actual Sum slice. -/
def secondReply (scratch : Memory) (u : State) : Option State :=
  if u.pc = btcdRV64Sha256Base ∧ u.regs 1 = btcdRV64DoubleHashRawBase + 192 ∧
      u.regs 2 = driverSP ∧ u.regs 27 = 0x6000 ∧
      (readLE u.mem (u.regs 27 + 16) 8).toNat < (u.regs 2 + -64).toNat ∧
      u.regs 10 = sumPtr ∧ u.regs 11 = 32 ∧ u.regs 12 = 32 then
    some (resume u 0xdead (streamPrivate (u.regs 2) scratch (shaArgs u)))
  else none

/-- The actual slice determines the one-shot result. The service
writes at SP+8 and uses its three spill slots at SP+40, +48 and +56. -/
structure SecondGrant (baseMem : Memory) (scratch : Memory) (prior : List UInt8)
    (u v : State) : Prop where
  /-- The reached one-shot call supplies the actual first digest. -/
  call : SecondCall baseMem prior u
  /-- The original goroutine guard is readable. -/
  guard : DataAccess permissions.readable (u.regs 27 + 16) 8
  /-- The full callee frame fits above the guard. -/
  room : 0x7000 + 192 ≤ (u.regs 2).toNat
  /-- The scoped service accepts this request. -/
  reply : secondReply scratch u = some v
  /-- The result and all three measured spills precede the private stack effect. -/
  mem : v.mem = streamPrivate (u.regs 2) scratch (shaArgs u)
  /-- The caller returns to its own continuation. -/
  pc : v.pc = btcdRV64DoubleHashRawBase + 192
  /-- The stack and thread belong to the same driver. -/
  caller : v.regs 2 = driverSP ∧ v.regs 27 = 0x6000

/-- For every choice of lower stack bytes the reached call admits
the scoped SHA response and recovers the same caller. -/
theorem SecondCall.grant (call : SecondCall baseMem prior u) (scratch : Memory) :
    ∃ v, SecondGrant baseMem scratch prior u v := by
  refine ⟨resume u 0xdead (streamPrivate (u.regs 2) scratch (shaArgs u)),
    call, ?_, by rw [call.caller.1]; decide, ?_, by rw [resume], call.link, call.caller⟩
  · rw [call.caller.2]; exact ⟨by decide, readable (by decide)⟩
  exact ite_eq_left ⟨call.pc, call.link, call.caller.1, call.caller.2,
    by rw [call.caller.2, call.held.guard, call.caller.1]; decide, call.slice⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
