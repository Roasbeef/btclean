import BtcLean.Impl.ISA.RV64.EngineWitnessIssueSpace

/-!
  # The RV64 script-error allocation response

  We model successful allocation. The checked caller supplies the
  type and size, and the stack guard excludes the stack-growth spill.

  Checked claims:
  * The new 24-byte object is fully zeroed outside earlier allocations.
  * Every scratch choice preserves the active link and the prior heap.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

/-- The allocation clears the exact target after any private stack use. -/
def issueHeap (scratch m : Memory) : Memory :=
  fun x => if issuePtr.toNat ≤ x.toNat ∧ x.toNat < issuePtr.toNat + 24 then 0
    else issueStack scratch m x

/-- Only the reached script-error type request with its original
stack, guard and 24-byte size is serviced. -/
def issueReply (scratch : Memory) (r : State) : Option State :=
  if r.pc = btcdRV64NewObjectBase ∧ r.regs 1 = btcdRV64OpcodeCheckSigBase + 1996 ∧
      r.regs 2 = checkSigSP ∧ r.regs 27 = 0x6000 ∧
      (readLE r.mem (r.regs 27 + 16) 8).toNat < (r.regs 2).toNat ∧
      r.regs 10 = btcdRV64ScriptErrorTypeBase ∧ readLE r.mem (r.regs 10) 8 = 24 then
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
  ptr : v.regs 10 = issuePtr
  /-- The protected bytes exclude this new allocation. -/
  fresh : Allocated permissions issueLive checkSigSP (v.regs 10) 24
  /-- The entire new object is zeroed. -/
  zero : Span (fun x => v.mem x = 0) (v.regs 10) 24
  /-- The chosen private scratch is writable. -/
  stack : Span permissions.writable 0x7000 issueScratch

/-- The allocator responds on the actual tag-error branch for any
private stack contents, preserving every caller-protected byte. -/
theorem IssueCall.serve {z r : State} (call : IssueCall z r)
    (guard : readLE r.mem (0x6000 + 16) 8 = 0x7000) (scratch : Memory) :
    ∃ v, FreshIssue scratch r v := by
  obtain ⟨⟨pc, link, sp, g, typ, _, _, _, _, size⟩, _⟩ := call
  refine ⟨resume r issuePtr (issueHeap scratch r.mem), ?_, ⟨rfl, rfl, rfl, ?_⟩,
    rfl, issueSpace, ?_, writable (by decide) (by decide)⟩
  · unfold issueReply
    exact ite_eq_left ⟨pc, link, sp, g, by rw [g, sp, guard]; decide, typ, size⟩
  · intro x alive
    have outside : ¬(issuePtr.toNat ≤ x.toNat ∧ x.toNat < issuePtr.toNat + 24) :=
      fun h => Nat.not_le.mpr alive.1 h.1
    simp only [resume, issueHeap, ite_eq_right outside,
      issueStack, ite_eq_right (Nat.not_lt.mpr alive.2)]
  change Span (fun x => issueHeap scratch r.mem x = 0) issuePtr 24
  apply interval (by decide)
  intro x lo hi
  exact ite_eq_left ⟨lo, hi⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
