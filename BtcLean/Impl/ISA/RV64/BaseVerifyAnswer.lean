import BtcLean.Impl.ISA.RV64.ExecuteProofInvoke
import BtcLean.Impl.ISA.RV64.ExecuteProofLeave
import BtcLean.Impl.ISA.RV64.ExecuteProofReturn
import BtcLean.Impl.ISA.RV64.ExecuteProofRoute
import BtcLean.Impl.ISA.RV64.BaseVerifyRecord

/-!
  # The return of the RV64 base verifier

  The method returns the ECDSA verdict in the low byte of one register. This
  module states that return and names the addresses of the ECDSA call.

  Checked claims:
  * The area of the ECDSA call lies inside the area of the method.
-/

namespace BtcLean.Impl.ISA.RV64.BaseVerify

open BtcLean.Script (pushEncoding findAndDelete)
open BtcLean.Script.Sighash (legacyBody)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend.TxRead (count)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {c : Call}
  {code sig key msg : List UInt8} {method : UInt8} {m heap base : Memory} {msgAt : Word}
  {spent k size width : Nat} {s t : State}

/-- The low byte of a returned verdict. -/
def verdict (key der msg : List UInt8) : Word :=
  if Secp256k1.Ecdsa.verifyEncoded false key der msg then 1 else 0

/-- The state after the return. -/
structure Answer (H : GoHeap) (S V : Service) (c : Call) (bit : Word) (spent : Nat)
    (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = c.sp + 160
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The low byte of the result register is the verdict. -/
  bit : t.regs 10 &&& 0xff = bit
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : (c.area S V).Step H spent m t.mem
  /-- The slot of the caller's own link is unchanged. -/
  link : ∀ i < 8, t.mem (c.sp + word (160 + i)) = m (c.sp + word (160 + i))

/-- The addresses of the ECDSA call. -/
def Call.ecdsa (c : Call) : Ecdsa.Call :=
  ⟨c.sp - word 104, c.thread, btcdRV64VerifySigCheckBase + 106⟩

/-- The area of the ECDSA call lies inside the area of the call. -/
theorem Call.ecdsa_fits (c : Call) (S V : Service) :
    104 + V.depth ≤ (c.area S V).depth ∧ 80 ≤ 104 + (c.area S V).top := by
  constructor
  · change 104 + V.depth ≤ 240 + S.depth + V.depth
    omega
  change 80 ≤ 104 + 176
  decide

end BtcLean.Impl.ISA.RV64.BaseVerify
