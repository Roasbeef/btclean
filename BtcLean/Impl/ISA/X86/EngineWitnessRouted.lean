import BtcLean.Impl.ISA.X86.EngineWitnessRouteCode
import BtcLean.Impl.ISA.X86.EngineWitnessCopiedInputs
import BtcLean.Impl.ISA.X86.ExecuteVerifierRoute

/-!
  # Routing the x86-64 verification request

  Checked claims:
  * The nil interface leads to the linked verifier's entry.
  * A parse error reaches the allocation entry with its struct descriptor.
  * The actual CALL and argument stores preserve the transaction layout.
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

variable {method : UInt8} {b d q r : State}

/-- Both calls put the return address one word below the active handler frame. -/
def issueSP : Word := checkFrame + 288

/-- The verifier receives the just-copied object. The saved link points
back to the instruction after this CALL. -/
def SigVerifierCall (q r : State) : Prop :=
  r.pc = btcdAMD64SigVerifierVerifyBase ∧ r.regs 0 = resultSP + 424 ∧
  r.mem = storeLE 8 q.mem issueSP (btcdAMD64OpcodeCheckSigBase + 2331)

/-- Allocation receives the struct type, with both error words saved
by the caller before it pushes the +2245 link. -/
def IssueCall (q r : State) : Prop :=
  r.pc = btcdAMD64NewObjectBase ∧ r.regs 0 = btcdAMD64ScriptErrorTypeBase ∧
  r.mem = savedIssue q.mem issueSP (q.regs 7) (q.regs 6)

/-- The actual interface selects the linked call. Both paths retain
the caller's frame, thread, zero register and loaded ranges. -/
structure Routed (q r : State) : Prop where
  /-- The checked caller executed through the selected CALL. -/
  trace : CheckedTrace permissions q r
  /-- All code and descriptors remain available. -/
  code : RouteCode r.mem
  /-- The frame and Go ABI survive the setup and call. -/
  stack : r.regs 4 = issueSP ∧ r.regs 5 = q.regs 5 ∧ r.regs 14 = 0x6000 ∧
    r.fsBase = q.fsBase ∧ r.regs 46 = 0 ∧ r.regs 47 = 0
  /-- The preserved tag selects the actual target. -/
  arm : if q.regs 7 = 0 then SigVerifierCall q r else IssueCall q r

/-- The two saved words and the pushed link fit the first 736 bytes
starting at the callee's SP. -/
theorem savedIssue_framed (q : State) :
    Framed q.mem (savedIssue q.mem issueSP (q.regs 7) (q.regs 6)) issueSP 736 := by
  intro x n away
  have gap : DisjointRead issueSP 8 x n := away.storeField 0 8 (by decide)
  erw [savedIssue, gap.read_store, (away.storeField 728 8 (by decide)).read_store,
    (away.storeField 384 8 (by decide)).read_store]

/-- The verifier setup writes only a link. The allocator setup also
saves the interface pair. Both preserve every caller-protected range. -/
theorem Routed.kept (route : Routed q r) : Core.Heap.Preserved live old 296 q.mem r.mem := by
  have arm := route.arm
  split at arm
  · rw [arm.2.2]
    exact fun _ _ span gap => (outside (by decide) (by decide) span gap).read_store _ _
  rw [arm.2.2]
  exact fun _ _ span gap => savedIssue_framed _ _ _ (outside (by decide) (by decide) span gap)

/-- A nil error reaches sigVerifier.Verify with the local object.
The other arm saves the non-nil pair and requests a script error. -/
theorem Copied.route (copy : Copied signature d q) (code : RouteCode q.mem) :
    ∃ r, Routed q r := by
  have pc := copy.pc
  have top : q.regs 4 = issueSP + 8 := copy.stack.1
  by_cases good : q.regs 7 = 0
  · rw [ite_eq_left good] at pc
    obtain ⟨_, r, path, entry, mem, rsp, bp, g, fs, lo, hi, ptr⟩ :=
      callSigVerifier (f := q.flags) (fs := q.fsBase) code.handler.1 code.handler.2.1
        (writable (by decide) (by decide)) top
    rw [← pc] at path
    refine ⟨r, path, ?_, ⟨rsp, bp, g.trans copy.stack.2.2.1, fs,
      lo.trans copy.stack.2.2.2.2.1, hi.trans copy.stack.2.2.2.2.2⟩, ?_⟩
    · rw [mem]
      exact code.after fun _ _ span gap => (outside (by decide) (by decide) span gap).read_store _ _
    rw [ite_eq_left good]
    exact ⟨entry, ptr, mem⟩
  rw [ite_eq_right good] at pc
  obtain ⟨_, r, path, entry, mem, rsp, bp, g, fs, lo, hi, typ⟩ :=
    allocateIssue (f := q.flags) (fs := q.fsBase) code.handler.1 code.handler.2.1
      (writable (by decide) (by decide)) top
  rw [← pc] at path
  refine ⟨r, path, ?_, ⟨rsp, bp, g.trans copy.stack.2.2.1, fs,
    lo.trans copy.stack.2.2.2.2.1, hi.trans copy.stack.2.2.2.2.2⟩, ?_⟩
  · rw [mem]
    exact code.after fun _ _ span gap =>
      savedIssue_framed _ _ _ (outside (by decide) (by decide) span gap)
  rw [ite_eq_right good]
  exact ⟨entry, typ, mem⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
