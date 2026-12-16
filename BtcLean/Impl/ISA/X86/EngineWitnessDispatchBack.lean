import BtcLean.Impl.ISA.X86.EngineWitnessDispatchLinks

/-!
  # CHECKSIG receives the actual verification bit

  Checked claims:
  * All four RETs restore the handler frame and deliver the
    measured verification result at CHECKSIG +2331.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


variable {r : State}

/-- Four particular checked epilogues deliver the verifier Boolean
without modifying the caller's memory or thread state. -/
structure CryptoReturned (r s t : State) : Prop where
  /-- Each linked return uses its own local stack. -/
  path : ∃ u v w,
    DispatchExit s u (btcdAMD64CheckSignatureBase + 38) (selectorSP + 8) (selectorSP + 24) ∧
    DispatchExit u v (btcdAMD64BaseSigVerifierVerifyBase + 269) (removalSP + 8)
      (removalSP + 160) ∧
    DispatchExit v w (btcdAMD64SigVerifierVerifyBase + 61) (methodSP + 8) (methodSP + 24) ∧
    DispatchExit w t (btcdAMD64OpcodeCheckSigBase + 2331) (issueSP + 8) (r.regs 5)
  /-- This is the handler's instruction after its call. -/
  pc : t.pc = btcdAMD64OpcodeCheckSigBase + 2331
  /-- The stack and BP match the original caller. -/
  caller : t.regs 4 = issueSP + 8 ∧ t.regs 5 = r.regs 5 ∧ t.regs 14 = s.regs 14 ∧
    t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47
  /-- All four epilogues leave the memory unchanged. -/
  mem : t.mem = s.mem
  /-- The result remains the one supplied by the ECDSA response. -/
  value : t.regs 0 = s.regs 0

/-- All caller links and executable images survive the scoped
response and give the linked four-return path to the original handler. -/
theorem CryptoGrant.returns (grant : CryptoGrant scratch f s) (call : CryptoAt d e f)
    (route : SelectorAt d e) (reached : DispatchAt j y d) (invoke : RemovalEntry r x j) :
    ∃ t, CryptoReturned r s t := by
  obtain ⟨p, a, q, b⟩ := grant.inner call route reached
  obtain ⟨h, c, k, z⟩ := grant.outer call route reached invoke
  have kept := grant.kept call route
  obtain ⟨u, first⟩ := DispatchExit.restoreKind (reached.images.kind.after kept)
    grant.pc grant.caller.1 p a
  obtain ⟨v, second⟩ := DispatchExit.restoreCache (s := u)
    (by rw [first.mem]; exact reached.images.cache.after kept) first.target first.top
    (bp := removalSP + 160) (by rw [first.mem]; exact q) (by rw [first.mem]; exact b)
  obtain ⟨w, third⟩ := DispatchExit.restoreBase (s := v)
    (by rw [second.mem, first.mem]; exact reached.images.base.after kept)
    second.target second.top (bp := methodSP + 24)
    (by rw [second.mem, first.mem]; exact h) (by rw [second.mem, first.mem]; exact c)
  obtain ⟨t, last⟩ := DispatchExit.restoreOuter (s := w)
    (by rw [third.mem, second.mem, first.mem]; exact reached.images.original.verify.after kept)
    third.target third.top (bp := r.regs 5)
    (by rw [third.mem, second.mem, first.mem]; exact k)
    (by rw [third.mem, second.mem, first.mem]; exact z)
  refine ⟨t, ⟨u, v, w, first, second, third, last⟩, last.target,
    ⟨last.top, last.saved, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [last.abi.1, third.abi.1, second.abi.1, first.abi.1]
  · rw [last.abi.2.1, third.abi.2.1, second.abi.2.1, first.abi.2.1]
  · rw [last.abi.2.2.1, third.abi.2.2.1, second.abi.2.2.1, first.abi.2.2.1]
  · rw [last.abi.2.2.2, third.abi.2.2.2, second.abi.2.2.2, first.abi.2.2.2]
  · rw [last.mem, third.mem, second.mem, first.mem]
  rw [last.value, third.value, second.value, first.value]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
