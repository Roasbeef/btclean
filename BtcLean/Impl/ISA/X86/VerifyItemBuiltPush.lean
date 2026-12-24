import BtcLean.Impl.ISA.X86.VerifyItemBodyReturn
import BtcLean.Impl.ISA.X86.VerifySavedPairBuiltPush

/-!
  # The complete signature push and the retained interpreter with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * Direct and external payloads return with the same canonical encoding.
  * All caller and backup reads outside the nested frame survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.CheckSig

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer Earlier)
open Core.StackItems (withRegion withItems)
open GetOp (UserPermit)
variable {atPLT returned : State}

open BtcLean.Impl.ISA.RV64 (Span)

variable {done last : State} {buffer : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual builder execution publishes the complete canonical
push, with the selected storage and exact input pointers. -/
structure ItemBuiltPush (hash signature key : List UInt8) (ptr address array buffer : Word)
    (s t done last : State) : Prop where
  /-- The measured branch chooses the inline shift or separate capacity. -/
  path : ∃ z out y x stub after,
    ItemSignatureHeader hash signature key array ptr address s t z out y ∧
    AtCapacity signature ptr y x ∧ AtPayloadEnd signature buffer after done ∧
    ((signature.length ≤ 27 ∧ buffer = pushObject ∧
      PayloadCall signature ptr x stub ∧ DirectShift signature stub after) ∨
    (27 < signature.length ∧ buffer = signatureBuffer ∧
      readLE last.mem (pushObject + 8) 4 =
        word (Spend.signatureCapacity (Script.pushEncoding signature).length) ∧
      SeparateBuffer array ptr address signature key ∧
      ∃ back, GrownPath array ptr address signature key y x back ∧
        ExternalMove signature ptr back stub after))
  /-- Both scripts, both vector headers, all saves and both links agree at RET. -/
  pushed : ItemAtPush hash signature key ptr address array buffer s t done last

/-- The actual header and measured capacity branch reach the checked
return with the exact push and the original EvalChecksig registers. -/
theorem ItemSignatureHeader.build
    (h : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (cap : AtCapacity signature ptr y x)
    (earlier : Earlier live [(ptr, signature), (address, key)])
    (slots : array = Core.SequencePool.headers 4)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    ∃ buffer done last, ItemBuiltPush hash signature key ptr address array buffer s t done last :=
        by
  by_cases short : signature.length ≤ 27
  · obtain ⟨stub, call⟩ := startItemInline cap h short
    obtain ⟨after, shift⟩ := inlineItemShift call h cap size short
    obtain ⟨done, last, point, ret⟩ := returnItemInline shift call h cap size short
    exact ⟨pushObject, done, last, ⟨z, out, y, x, stub, after, h, cap, point,
      .inl ⟨short, rfl, call, shift⟩⟩, ret⟩
  have large := Nat.lt_of_not_ge short
  obtain ⟨back, growth, fresh⟩ := h.growth cap earlier slots size large limit
  obtain ⟨stub, after, done, last, move, point, room, ret⟩ :=
    returnItemExternal growth h earlier slots size large limit
  exact ⟨signatureBuffer, done, last, ⟨z, out, y, x, stub, after, h, cap, point,
    .inr ⟨large, rfl, room, fresh, back, growth, move⟩⟩, ret⟩

/-- The builder preserves the outer caller from the helper's initial
copy through the checked return and all payload writes. -/
theorem ItemBuiltPush.keeps
    (h : ItemBuiltPush hash signature key ptr address array buffer s t done last) :
    CheckKeeps s.mem last.mem := by
  obtain ⟨_, _, _, _, _, _, header, _⟩ := h.path
  exact header.marker.start.start.path.keeps.trans h.pushed.returned.keeps

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
