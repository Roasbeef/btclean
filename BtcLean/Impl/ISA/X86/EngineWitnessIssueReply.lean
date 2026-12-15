import BtcLean.Impl.ISA.X86.EngineWitnessIssueSpace

/-!
  # An explicit x86-64 script-error allocation response

  The runtime service models a successful allocation. No instructions
  inside runtime.newobject or its callees are checked here.

  Checked claims:
  * The linked request and the guard select the concrete service.
  * All caller-live bytes survive allocation of a distinct zeroed struct.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

/-- The allocation clears the exact target after any private stack use. -/
def issueHeap (scratch m : Memory) : Memory :=
  fun x => if issuePtr.toNat ≤ x.toNat ∧ x.toNat < issuePtr.toNat + 24 then 0
    else clobber m scratch issueSP x

/-- Only the reached script-error type request with its original
stack, guard and 24-byte size is serviced. -/
def issueReply (scratch : Memory) (r : State) : Option State :=
  if r.pc = btcdAMD64NewObjectBase ∧
      readLE r.mem (r.regs 4) 8 = btcdAMD64OpcodeCheckSigBase + 2245 ∧
      r.regs 4 = issueSP ∧ r.regs 14 = 0x6000 ∧
      (readLE r.mem (r.regs 14 + 16) 8).toNat < (r.regs 4).toNat ∧
      r.regs 0 = btcdAMD64ScriptErrorTypeBase ∧ readLE r.mem (r.regs 0) 8 = 24 then
    some (resume r issuePtr (issueHeap scratch r.mem))
  else none

/-- The allocator preserves its caller and returns a fresh zeroed
target at the supplied continuation. -/
structure FreshIssue (scratch : Memory) (r v : State) : Prop where
  /-- The service runs on the caller's request. -/
  reply : issueReply scratch r = some v
  /-- The external return restores the stack pointer and goroutine. -/
  caller : Next.Resumes issueLive r v
  /-- The returned pointer lies in the last heap window. -/
  ptr : v.regs 0 = issuePtr
  /-- The protected bytes exclude this new allocation. -/
  fresh : Allocated permissions issueLive issueSP (v.regs 0) 24
  /-- The entire new object is zeroed. -/
  zero : Span (fun x => v.mem x = 0) (v.regs 0) 24
  /-- The chosen private scratch is writable. -/
  stack : UserSpan permissions.writable 0x7000 issueScratch

/-- On the reached no-growth path the allocation uses no upper
argument spill. Every lower-stack byte down to the guard may change. -/
theorem Routed.serve (route : Routed q r) (issue : IssueCall q r)
    (link : readLE r.mem issueSP 8 = btcdAMD64OpcodeCheckSigBase + 2245)
    (guard : readLE r.mem (0x6000 + 16) 8 = 0x7000) (scratch : Memory) :
    ∃ a, FreshIssue scratch r a := by
  obtain ⟨sp, _, g, _⟩ := route.stack
  refine ⟨resume r issuePtr (issueHeap scratch r.mem), ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩,
    rfl, issueSpace, ?_, writable (by decide) (by decide)⟩
  · unfold issueReply
    exact ite_eq_left ⟨issue.1, by rw [sp, link], sp, g,
      by rw [g, sp, guard]; decide, issue.2.1, by rw [issue.2.1, route.code.info.size]⟩
  · intro x alive
    have away : ¬(issuePtr.toNat ≤ x.toNat ∧ x.toNat < issuePtr.toNat + 24) :=
      fun h => Nat.not_le.mpr alive.1 h.1
    simp only [resume, issueHeap, ite_eq_right away, clobber]
    exact ite_eq_right (Nat.not_lt.mpr alive.2)
  change Span (fun x => issueHeap scratch r.mem x = 0) issuePtr 24
  apply interval (by decide)
  intro x lo hi
  exact ite_eq_left ⟨lo, hi⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
