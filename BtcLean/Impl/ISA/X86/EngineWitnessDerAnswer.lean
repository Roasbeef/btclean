import BtcLean.Impl.ISA.X86.EngineWitnessDerClassify
import BtcLean.Impl.ISA.Spend.DerAssignment

/-!
  # The x86-64 positive errors.As reply

  The explicit service covers the reached non-wrapping script error
  and fresh target of the same pinned type. It compares the two type
  words, copies all 24 bytes and allows arbitrary lower scratch.

  Checked claims:
  * The reached call's response restores its actual saved link.
  * Both interfaces are spilled and both objects hold the original
    code, pointer and length.
  * All writes have permission and preserve disjoint reads.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

open TokenizerImages
open DerFailure

variable {fault : DerFailure} {c p : State} {scratch : Memory}

/-- The external positive case is restricted to the linked call with
the script-error pair and its fresh target. The result bit comes
from the received type words. -/
def derClassReply (scratch : Memory) (c : State) : Option State :=
  if c.pc = btcdAMD64ErrorsAsBase ∧
      readLE c.mem (c.regs 4) 8 = btcdAMD64OpcodeCheckSigBase + 2277 ∧
      c.regs 4 = issueSP ∧ c.regs 14 = 0x6000 ∧
      (readLE c.mem (c.regs 14 + 16) 8).toNat < (c.regs 4 - 16).toNat ∧
      c.regs 0 = btcdAMD64ErrorITabBase ∧ c.regs 3 = window 5 ∧
      c.regs 1 = btcdAMD64ScriptErrorPointerTypeBase ∧ c.regs 7 = issuePtr ∧ classBit c = 1 then
    some (resume c (classBit c)
      (assign c.mem scratch (c.regs 4) (c.regs 0) (c.regs 3) (c.regs 1) (c.regs 7)))
  else none

/-- The bit and assigned error come from the same service step at the
actual classifier entry point. -/
structure DerAnswer (scratch : Memory) (c p : State) : Prop where
  /-- The received arguments select the positive response. -/
  reply : derClassReply scratch c = some p
  /-- The classifier returns one to the actual CHECKSIG continuation. -/
  site : p.pc = btcdAMD64OpcodeCheckSigBase + 2277 ∧ p.regs 4 = resultSP ∧
    p.regs 14 = 0x6000 ∧ p.regs 0 = 1
  /-- The thread base, base pointer and zero register are restored. -/
  abi : p.regs 5 = c.regs 5 ∧ p.fsBase = c.fsBase ∧
    p.regs 46 = c.regs 46 ∧ p.regs 47 = c.regs 47
  /-- Both argument pairs remain spilled and the copy is byte-exact. -/
  effect : Assigned c.mem p.mem issueSP (c.regs 0) (window 5) (c.regs 1) issuePtr
  /-- The caller permits all stack writes and the fresh assignment. -/
  write : UserSpan permissions.writable 0x7000 (issueScratch + 40) ∧
    UserSpan permissions.writable issuePtr 24
  /-- The original object and the classifier's type-word reads are permitted. -/
  read : UserSpan permissions.readable (window 5) 24 ∧
    UserSpan permissions.readable (c.regs 0 + 8) 8 ∧
    UserSpan permissions.readable (c.regs 1 + 48) 8

/-- The script-error pair selects the positive reply for every
private stack, copying the caller's converted error to the new target. -/
theorem DerClassify.serve (call : DerClassify fault v c) (scratch : Memory) :
    ∃ p, DerAnswer scratch c p := by
  obtain ⟨pc, link, sp, thread⟩ := call.site
  obtain ⟨tag, obj, typ, dst⟩ := call.args
  let heap := assign c.mem scratch issueSP (c.regs 0) (window 5) (c.regs 1) issuePtr
  refine ⟨resume c 1 heap, ?_, ⟨link, congrArg (· + 8) sp, thread, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ?_, ⟨writable (by decide) (by decide), issueSpace.2.1⟩, ?_⟩
  · rw [derClassReply, ite_eq_left ⟨pc, link, sp, thread, by rw [call.guard, sp]; decide,
      tag, obj, typ, dst, call.bit⟩, call.bit, sp, obj, dst]
  · exact assigned c.mem scratch issueSP (c.regs 0) (window 5) (c.regs 1) issuePtr
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  rw [tag, typ]
  exact ⟨readable (by decide), readable (by decide), readable (by decide)⟩

/-- The handler's source and the target assigned by errors.As hold
the same concrete error code and string header. -/
theorem DerAnswer.fields (answer : DerAnswer scratch c p)
    (call : DerClassify fault v c) :
    ErrorAt p.mem (window 5) (word fault.code) fault.message.2.1 fault.message.2.2 ∧
    ErrorAt p.mem issuePtr (word fault.code) fault.message.2.1 fault.message.2.2 := by
  have source := call.source
  rw [call.args.2.1] at source
  exact answer.effect.fields source

/-- The caller's protected code and inputs survive the argument spills,
lower scratch and assignment to the fresh target. -/
theorem DerAnswer.kept (answer : DerAnswer scratch c p) :
    Core.Heap.Preserved live old 296 c.mem p.mem := by
  intro x n held gap
  have room := issueSpace
  have alive := (show RV64.Span issueLive x n from
    ⟨held.1, fun j hj => ⟨(held.2 j hj).1.trans_le (by decide),
      outside (by decide) (by decide) held gap j hj⟩⟩)
  exact answer.effect.read _ _ (outside (by decide) (by decide) held gap)
    (outside (by decide) (by decide) held gap) (room.apart alive)

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
