import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierCopied
import BtcLean.Impl.ISA.RV64.EngineWitnessRouteCode
import BtcLean.Impl.ISA.RV64.ExecuteVerifierRoute

/-!
  # Routing the RV64 CHECKSIG result to the next linked call

  Checked claims:
  * Both branches retain the original client text and preserved input bytes.
  * Nil reaches the verifier and a non-nil interface reaches a 24-byte request.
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

/-- The successful arm enters the linked method with the local
verifier as its receiver. -/
def SigVerifierCall (z r : State) : Prop :=
  r.pc = btcdRV64SigVerifierVerifyBase ∧ r.regs 1 = btcdRV64OpcodeCheckSigBase + 2048 ∧
  r.regs 2 = checkSigSP ∧ r.regs 27 = 0x6000 ∧ r.regs 10 = checkSigSP + 432 ∧
  r.mem = z.mem

/-- Failed parsing calls the allocator with the pinned struct
type after spilling the incoming interface pair. -/
def IssueCall (z r : State) : Prop :=
  ObjectCall permissions checkSigSP 0x6000 (btcdRV64OpcodeCheckSigBase + 1996)
    btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorType 24 r ∧
  r.mem = savedIssue z.mem checkSigSP (z.regs 13) (z.regs 14)

/-- The interface test leads to one of two actual calls, preserving
all the linked text and type data. -/
structure Routed (z r : State) : Prop where
  /-- Both paths follow the measured opcode bytes. -/
  trace : CheckedTrace permissions z r
  /-- The reached state retains all ten executable and data ranges. -/
  code : RouteCode r.mem
  /-- The interface tag decides which call is reached. -/
  arm : if z.regs 13 = 0 then SigVerifierCall z r else IssueCall z r

variable {z r d : State}

/-- The two spills avoid every live range outside the caller frame. -/
theorem savedIssue_kept (z : State) : Core.Heap.Preserved live old 296 z.mem
    (savedIssue z.mem checkSigSP (z.regs 13) (z.regs 14)) :=
  fun _ _ span gap => savedIssue_read _ _ _ _ (outside (by decide) (by decide) span gap)
    (outside (by decide) (by decide) span gap)

/-- Both branches preserve the same protected bytes, including
the original signature, key and transaction tables. -/
theorem Routed.kept (route : Routed z r) : Core.Heap.Preserved live old 296 z.mem r.mem := by
  have arm := route.arm
  split at arm
  · rw [arm.2.2.2.2.2]
    exact fun _ _ _ _ => rfl
  rw [arm.2]
  exact savedIssue_kept z

/-- Parsing success reaches the verifier directly. Failure preserves
the measured interface while requesting an allocation of 24 bytes. -/
theorem Copied.route (copy : Copied signature d z) (code : RouteCode z.mem) :
    ∃ r, Routed z r := by
  have pc := copy.pc
  by_cases good : z.regs 13 = 0
  · rw [ite_eq_left good] at pc
    obtain ⟨r, path, entry, link, top, g, vm, mem⟩ :=
      callSigVerifier code.handler.1 code.handler.2.1 copy.stack.1 good
    rw [← pc] at path
    refine ⟨r, path, mem.symm ▸ code, ?_⟩
    rw [ite_eq_left good]
    exact ⟨entry, link, top, g.trans copy.stack.2, vm, mem⟩
  rw [ite_eq_right good] at pc
  obtain ⟨r, path, entry, link, top, g, typ, mem⟩ :=
    allocateIssue code.handler.1 code.handler.2.1
      (outside (by decide) (by decide) code.handler.2.2.1 code.handler.2.2.2)
      code.allocJump.1 code.allocJump.2.1
      (outside (by decide) (by decide) code.allocJump.2.2.1 code.allocJump.2.2.2)
      (writable (by decide) (by decide)) (by decide) copy.stack.1
  rw [← pc] at path
  have after := code.after (savedIssue_kept z)
  rw [← mem] at after
  refine ⟨r, path, after, ?_⟩
  rw [ite_eq_right good]
  exact ⟨⟨entry, link, top, g.trans copy.stack.2, typ, after.allocate.1, after.allocate.2.1,
    after.target.1, after.target.2.1, by rw [typ, after.info.size]; rfl⟩, mem⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
