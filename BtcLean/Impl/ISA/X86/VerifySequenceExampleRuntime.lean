import BtcLean.Impl.ISA.X86.VerifySequenceExampleHistory
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceRuntime

/-!
  # A concrete responder for the general x86-64 push loop

  The first checkpoint has no spare slot. The remaining
  PUSHDATA1 fits the existing reader, then a checked copy doubles
  the array and retires the old header. The final reader delete
  uses the one-byte capacity.

  Checked claims:
  * The two-push program needs no reader growth, spare insertion or bulk move.
  * The responder supplies all reached calls under the general runtime contract.
-/

namespace BtcLean.Impl.ISA.X86.VerifySequenceExample

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.StackItems (Items withItems)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend
open VerifyWitness (sp low regs)
open VerifyPairExample
open Eval.Payload.Sequence
open Tokenizer (word)

set_option maxRecDepth 65536

private theorem beforeMove :
    StackCopy.beforeMove (inserting live 0x4900 1 [(0x5800, [0])]) 0x5600 1 =
      VerifyPairExample.prior := by
  funext x
  apply propext
  simp only [StackCopy.beforeMove, inserting, withItems, VerifyPairExample.prior,
    Eval.Payload.appending, Eval.Payload.withStack, Eval.Payload.withBuffer, StackCopy.withHeader,
    List.mem_singleton, exists_eq_left, List.length_cons, List.length_nil, Nat.mul_one]
  tauto

private theorem secondCopy (stack : Word) (s : State) :
    AddRuntime permissions (inserting live 0x4900 1 [(0x5800, [0])]) respond
      0 0x5300 sp low 0x6000 stack 0x5600 0x4900 1 1 1 s := by
  rw [AddRuntime, ite_eq_left (by decide)]
  intro call _ _
  constructor
  · rw [beforeMove]
    exact growth call
  intro array ptr t _ _ _ _ _
  exact releaseOld _ t

private theorem readerDelete (keep : Word → Prop) (start : State) :
    Eval.Payload.Releases permissions keep respond (0 + coreAMD64EvalScriptBase)
      sp 0x4900 1 start := by
  rintro call ⟨_, pc, _, _, stack, _, _, link, _, buf, _, size⟩
  refine ⟨_, ?_, resumed _ _ 0⟩
  simp only [respond, pc, stack, link, buf, size]
  rfl

/-- Every reader, stack insertion and cleanup obligation along this
two-push history has a concrete response for the general interpreter. -/
theorem interpreter (s : State) :
    Runtime permissions live respond 0 0x5300 sp low 0x6000 (regs 9) 0xc0ffee
      (0 + coreAMD64VerifyScriptBase + 523) (regs 6) (regs 6 + 5) s.regs s.flags s.mem
      PushExample.bytes PushExample.tokens := by
  refine ⟨VerifyPairExample.runtime _, ?_, ?_, ?_, ?_⟩
  · intro token rest eq
    change [first, second] = token :: rest at eq
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact ⟨allocations _, fun larger => False.elim ((by decide : ¬1 < first.data.length) larger)⟩
  · intro h call path _ _ larger
    rcases history path with one | two
    · rw [one] at larger
      exact False.elim ((by decide +kernel :
        ¬1 < (Core.Output.payload [76, 1, 1]).length) larger)
    rw [two] at larger
    exact False.elim ((by decide +kernel : ¬1 < (Core.Output.payload []).length) larger)
  · intro h op tail token rest buf entry path bytes parse read _ _
    rcases history path with one | two
    · rw [one] at bytes read ⊢
      change (76 : UInt8) :: [1, 1] = op :: tail at bytes
      obtain ⟨rfl, rfl⟩ := List.cons.inj bytes
      rw [decoded.2, Option.some.injEq, Prod.mk.injEq] at parse
      obtain ⟨rfl, rfl⟩ := parse
      rw [reused read]
      exact secondCopy _ _
    rw [two] at bytes
    cases bytes
  intro h path _ empty _ _
  rw [exhausted path empty]
  exact readerDelete _ _

end BtcLean.Impl.ISA.X86.VerifySequenceExample
