import BtcLean.Impl.ISA.X86.VerifyUnlockHashText
import BtcLean.Impl.ISA.X86.VerifyUnlockSha
import BtcLean.Impl.ISA.X86.EvalHashContext

/-!
  # The SHA-256 constructor on the x86-64 key-hash path

  The direction flag comes from the actual SysV allocator
  response. Its input value is unrestricted. The two interpreter
  calls and the duplication retain the linked hash routines.

  Checked claims:
  * The 104-byte context clear uses a proven forward direction.
  * The linked constructor is reached with all six images intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open Core.SequencePool (reader)
open Core.StackItems (withRegion)
open BtcLean.Impl.ISA.RV64 (Span)

variable {array fresh : Word} {t u call out last ctor : State}

/-- The concrete allocator returns with DF clear. Every checked
instruction between the return and the context clear preserves it. -/
theorem direction (req : Eval.Hash.Requested permissions 0 sp 0x6000 array u call)
    (reply : respond call = some out)
    (ready : Eval.Hash.Ready permissions coreAMD64EvalScriptBase sp (reader 20) out last) :
    last.directionFlag = false := by
  have src := digestAt req.pc req.top req.link req.size
  rw [src, Option.some.injEq] at reply
  subst out
  unfold State.directionFlag dfSlot
  rw [ready.extra]
  exact (VerifyWitness.resume_direction _ _).1

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked prefix can clear the context and call the linked
SHA-256 constructor, preserving the code of both hash objects. -/
theorem ShaPrefix.invoke
    (start : ShaPrefix sig hash signature key old ptr address v array fresh t u call out last)
    (size : hash.length = 20) :
    ∃ ctor, Eval.Hash.Constructor permissions 0 sp last ctor ∧ HashText ctor.mem ∧
      Mapped coreAMD64EvalScriptBase coreAMD64EvalScript ctor.mem := by
  obtain ⟨_, copy, run, entry, req, reply, _, mem, _, ready, rsp, _, _, ctx, _⟩ := start
  obtain ⟨_, lock, srun, _, _, kept, _⟩ := copy
  have text := HashText.initial sig
    ((Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000))
  have before := (text.after lock.frame.2).path srun
  have images : HashText t.mem := by
    apply before.after
    intro a code mapped ex span i hi
    have env := lock.inputs.copy
    exact (kept.byte (span.mono fun _ h => .inl h)
      (Eval.Payload.textAway env.write ex)
      ((Eval.Payload.textAway lock.program.write ex).storeField 736 24 (by decide))
      (Eval.Payload.textAway env.output.2.2.1 ex) hi).trans (mapped i hi)
  have onAlloc := (images.path run).path req.path
  rw [← mem] at onAlloc
  have methods := onAlloc.path ready.path
  obtain ⟨_, _, _, entered, _⟩ := entry
  have fr := entered.2.2.2.1
  have source := Eval.preserve req.path fr.image fr.exec
  rw [← mem] at source
  have image := Eval.preserve ready.path source fr.exec
  obtain ⟨ctor, invoked⟩ := Eval.Hash.Ready.constructor (bias := 0) ready image fr.exec
    methods.shaCtor (executable (by decide) (by decide +kernel)) rsp
    (direction req reply ready) ctx req.aligned req.read (writable (by decide) (by decide))
  exact ⟨ctor, invoked, methods.path invoked.path,
    Eval.preserve invoked.path image fr.exec⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
