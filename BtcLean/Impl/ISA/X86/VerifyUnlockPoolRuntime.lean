import BtcLean.Impl.ISA.X86.VerifyUnlockCopy
import BtcLean.Impl.ISA.X86.VerifyUnlockPoolKeyHash

/-!
  # The x86-64 OP_DUP runtime after two unlocking pushes

  Replay the supply invariant through the actual unlocking history,
  its reader release, the return to the verifier and the locking
  opcode read. There is no outstanding reader at the temporary call.

  Checked claims:
  * The two-item caller reaches OP_DUP with the counter equal to two.
  * The pool supplies all temporary and growth requests, including
    the release of the original array and the temporary.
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

/-- At the locking handler the capacity-indexed array and all
earlier data are known. The counter agrees with the stack depth. -/
theorem inherited (init : Supply m 0) (seq : Spend.PushSequence sig tokens)
    (limit : tokens.length ≤ 1001)
    (path : DupPrefix permissions live respond 0 move sp low 0x6000 0xc0ffee src
      (src + word sig.length) data stop registers .unknown m sig tail old count items v) :
    old = headers count ∧ Earlier live items ∧ Supply v.mem items.length := by
  obtain ⟨_, _, first, caller, _, run, _⟩ := path
  obtain ⟨s, back, last, entry, _, reached, cleanup, _, ret, _⟩ := first
  obtain ⟨h, calls, _, rfl, rfl, rfl, _, ⟨release, pc, _⟩, reply, _⟩ := reached
  have start : Supply s.mem 0 := init.frame (fun _ out => entry.frame out)
  have layout := history start seq limit calls
  have finish := (layout.counter.path release).delete pc reply
  exact ⟨layout.slots, layout.earlier, ((finish.path (cleanup.tail ret)).path caller).path run⟩

/-- Both transfers and both releases have concrete responses whenever
the locking OP_DUP follows the two recorded scriptSig pushes. -/
theorem runtime {first second : Script.Token}
    (init : Supply m 0) (seq : Spend.PushSequence sig [first, second])
    (path : DupPrefix permissions live respond 0 move sp low 0x6000 0xc0ffee src
      (src + word sig.length) data stop registers .unknown m sig tail old count
        [(ptr, first.data), (address, second.data)] v) :
    Eval.Dup.HandlerRuntime permissions
      (withItems live [(ptr, first.data), (address, second.data)]) respond 0 move sp low
      0x6000 (sp + 1984#64) old address second.data.length v 2 := by
  obtain ⟨rfl, prior, supply⟩ := inherited init seq (by simp) path
  have full := path.capacity rfl
  subst count
  obtain ⟨pos, bound⟩ := seq.bounds second (by simp)
  refine ⟨Dup.allocatorAt supply prior (by simp) pos bound, ?_,
    Dup.growthAt supply prior (by simp) bound, ?_⟩
  · intro _
    exact ⟨supply.2, Core.StackItems.prior _ (held (by decide +kernel)),
      Core.StackItems.prior _ (held (by decide)),
      separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide), library _⟩
  rintro _ _ _ _ _ _ _ _ call ⟨_, pc, _⟩
  exact ⟨_, deleteAt pc, VerifyPairExample.resumed _ _ _⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
