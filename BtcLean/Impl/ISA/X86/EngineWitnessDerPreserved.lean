import BtcLean.Impl.ISA.X86.EngineWitnessDerAnswer

/-!
  # The x86-64 caller frame after the typed assignment

  The assigned record, both interface arguments and the callee's private
  bytes are disjoint from the dispatcher's saved frame.

  Checked claims:
  * Both services preserve the two handler spills.
  * The return link, saved base pointer and all higher frames survive.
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

variable {fault : DerFailure} {d q r c p e y result : State} {scratch temp : Memory}
  {sig h : List UInt8}

/-- The classifier assignment and allocation preserve earlier live bytes
outside the two interface pairs and the saved continuation. -/
theorem DerAnswer.before (answer : DerAnswer temp c p)
    (site : DerClassify fault v c) (fresh : FreshIssue scratch r v)
    {x : Word} {n : Nat} (held : RV64.Span issueLive x n)
    (gap : DisjointRead issueSP 40 x n) :
    readLE p.mem x n = readLE r.mem x n := by
  have slot : DisjointRead issueSP 8 x n := by simpa using gap.storeField 0 8 (by decide)
  have low : DisjointRead 0x7000 (DerFailure.stackSize issueSP) x n :=
    fun j hj => (held.2 j hj).2
  rw [answer.effect.read _ _ low (gap.storeField 8 32 (by decide)) (issueSpace.apart held),
    site.memory, slot.read_store, fresh.caller.2.2.2.2.2.2.2.read held]

/-- The checked spills and the two services preserve the controller's
saved stack, higher callers and original descriptor reads. -/
theorem DerAnswer.higher (answer : DerAnswer temp c p)
    (site : DerClassify fault v c) (fresh : FreshIssue scratch r v)
    (issue : DerIssue fault q r) (copied : DerCopied m fault signature a d q) :
    EqualKept a.mem p.mem := by
  have first := SigLocals.frame issue.route.frame (by decide) (by decide)
  intro x n held gap depth
  have earlier : RV64.Span issueLive x n :=
    ⟨held.1, fun j hj => ⟨(held.2 j hj).trans_le (by decide),
      le_trans (by decide) (gap j hj)⟩⟩
  rw [answer.before site fresh earlier
    (gap.storeField (issueSP.toNat - 0x7000) 40 (by decide)),
    first _ _ held gap, copied.higher _ _ held gap depth]

/-- CHECKSIG can recover its two error words, its caller's saved base
pointer and the original dispatch return address. -/
theorem DerAnswer.reload (answer : DerAnswer temp c p)
    (site : DerClassify fault v c) (fresh : FreshIssue scratch r v)
    (issue : DerIssue fault q r) (copied : DerCopied m fault signature a d q) :
    readLE p.mem (resultSP + 376) 8 = btcdAMD64ErrorITabBase ∧
    readLE p.mem (resultSP + 720) 8 = window 5 ∧
    readLE p.mem (resultSP + 1048) 8 = a.regs 5 ∧
    readLE p.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (answer.before site fresh (issueCaller (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans issue.tag
  · exact (answer.before site fresh (issueCaller (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans issue.object
  · exact (answer.before site fresh (issueCaller (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans
      ((issue.route.frame _ _ (separate (by decide) (by decide) (by decide))).trans copied.saved)
  exact (answer.before site fresh (issueCaller (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans
    ((issue.route.frame _ _ (separate (by decide) (by decide) (by decide))).trans copied.dispatch)

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
