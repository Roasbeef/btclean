import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSecondCall

/-!
  # The x86-64 one-shot SHA service on the first digest

  Checked claims:
  * The measured driver call satisfies the ordinary frame and exact 32-byte argument checks.
  * The original SHA effect and ABI supply a response for every permitted private stack.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- This call-site guard accepts only the actual second hash call.
The output, spills, volatile registers and private stack use the same
primitive effect and ABI as the earlier HASH160 helper. -/
def secondReply (scratch : Memory) (u : State) : Option State :=
  if u.pc = btcdAMD64Sha256Base ∧ readLE u.mem (u.regs 4) 8 = btcdAMD64DoubleHashRawBase + 187 ∧
      u.regs 4 = driverSP ∧ u.regs 14 = 0x6000 ∧
      (readLE u.mem (u.regs 14 + 16) 8).toNat < (u.regs 4 - 64).toNat ∧
      u.regs 0 = sumPtr ∧ u.regs 3 = 32 ∧ u.regs 1 = 32 then
    some (resume u 0xdead (shaEffect scratch u))
  else none

/-- The service uses the original one-shot result effect and actual
32-byte input, returning the output directly above its link. -/
structure SecondGrant (p : Permissions) (scratch : Memory) (prior : List UInt8)
    (u v : State) : Prop where
  /-- The original driver made this submission. -/
  call : SecondCall p prior u
  /-- The service supplies the entire state. -/
  reply : secondReply scratch u = some v
  /-- The result and argument spills precede arbitrary private writes. -/
  mem : v.mem = shaEffect scratch u
  /-- The loaded link returns to the driver's copy instructions. -/
  pc : v.pc = btcdAMD64DoubleHashRawBase + 187
  /-- The original driver registers and thread survive. -/
  caller : v.regs 4 = driverSP + 8 ∧ v.regs 5 = driverSP + 104 ∧
    v.regs 14 = 0x6000 ∧ v.regs 46 = 0 ∧ v.regs 47 = 0
  /-- The segment base is unchanged. -/
  fs : v.fsBase = u.fsBase

/-- The reached second call admits the SHA response for every allowed scratch. -/
theorem SecondCall.grant (call : SecondCall p prior u) (scratch : Memory) :
    ∃ v, SecondGrant p scratch prior u v := by
  have reply : secondReply scratch u = some (resume u 0xdead (shaEffect scratch u)) :=
    ite_eq_left ⟨call.pc, call.link, call.caller.1, call.caller.2.2.1, call.room.1, call.slice⟩
  exact ⟨resume u 0xdead (shaEffect scratch u), call, reply, by rw [resume], call.link,
    ⟨congrArg (· + 8) call.caller.1, call.caller.2⟩, Eq.refl u.fsBase⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
