import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSumReply

/-!
  # The incremental SHA grant on RV64

  Checked claims:
  * Every lower private stack realizes the same scoped 32-byte allocation.
  * The destination is separated from all earlier buffer allocations.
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

/-- The reached method and the empty prefix give a fresh 32-byte result. -/
structure WireSumGrant (baseMem : Memory) (scratch : Memory) (prior : List UInt8)
    (s t : State) : Prop where
  /-- The call is the same request with the actual stream. -/
  req : WireSumRequest baseMem prior s
  /-- The linked Sum body is executable. -/
  code : Loaded live old s.mem btcdRV64ShaSumBase btcdRV64ShaSum
    (TextAccess permissions btcdRV64ShaSumBase btcdRV64ShaSum.size)
  /-- The caller receives the explicit primitive response. -/
  reply : wireSumReply scratch s = some t
  /-- The fresh allocation is readable, writable, aligned and separate. -/
  fresh : Allocated permissions (bufferLive driverSP sumPtr) driverSP sumPtr 32
  /-- The output lies above the last method buffer in the same window. -/
  range : tagPtr.toNat + 4 ≤ sumPtr.toNat ∧ sumPtr.toNat + 32 ≤ (window 7).toNat
  /-- The response uses exactly the specified memory effect. -/
  mem : t.mem = sumMemory scratch s
  /-- The caller returns to the linked instruction after Sum. -/
  pc : t.pc = btcdRV64DoubleHashRawBase + 188
  /-- The stack and thread return intact. -/
  caller : t.regs 2 = driverSP ∧ t.regs 27 = 0x6000
  /-- The three return words describe the fresh slice. -/
  slice : t.regs 10 = sumPtr ∧ t.regs 11 = 32 ∧ t.regs 12 = 32

/-- Each lower private stack admits this specific fresh 32-byte allocation. -/
theorem WireSumRequest.grant (req : WireSumRequest baseMem prior s) (scratch : Memory) :
    ∃ t, WireSumGrant baseMem scratch prior s t := by
  exact ⟨sumResult scratch s, req, req.ready.methods.shaSum, req.accept scratch,
    bufferSpace (by decide) (by decide) (by decide) (by decide),
    by decide, by rw [sumResult], req.link, req.caller,
    Eq.refl sumPtr, Eq.refl (32 : Word), Eq.refl (32 : Word)⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
