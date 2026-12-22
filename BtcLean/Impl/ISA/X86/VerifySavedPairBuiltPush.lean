import BtcLean.Impl.ISA.X86.VerifySavedPairBodyReturn

/-!
  # The complete signature push and the retained interpreter

  The checked builder has two storage representations. The
  external case needs a concrete successful allocation distinct
  from the live reader and optional P2SH backup. Both return to
  the same instruction with the original consensus word in R13.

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

/-- All reads in the caller and saved pair are below the first
possible byte of the signature allocation. -/
theorem reserved.below (a : Word) (h : reserved a) : a.toNat < signatureBuffer.toNat := by
  rcases h with old | saved
  · exact (lower a old).trans (by decide)
  rw [BitVec.toNat_sub] at saved
  change (2 ^ 64 - 0x4580000 + a.toNat) % 2 ^ 64 < 4096 at saved
  change a.toNat < 0x4600000
  omega

/-- The builder's scratch, inline output and external allocation
leave all the caller's protected reads unchanged. -/
theorem SignatureReturned.keeps
    (h : SignatureReturned signature array buffer s t done last) : CheckKeeps t.mem last.mem :=
  fun a k span gap => h.reads a k (gap.storeField 3728 152 (by decide))
    (gap.storeField 3960 32 (by decide)) (outsideSignature reserved.below span)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual builder execution publishes the complete canonical
push, with the selected storage and exact input pointers. -/
structure BuiltPush (hash signature key : List UInt8) (ptr address array buffer : Word)
    (s t done last : State) : Prop where
  /-- The measured branch chooses the inline shift or separate capacity. -/
  path : ∃ z out y x stub after,
    SignatureHeader hash signature key array ptr address s t z out y ∧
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
  pushed : AtPush hash signature key ptr address array buffer s t done last

/-- The actual header and measured capacity branch reach the checked
return with the exact push and the original EvalChecksig registers. -/
theorem SignatureHeader.build
    (h : SignatureHeader hash signature key array ptr address s t z out y)
    (cap : AtCapacity signature ptr y x)
    (earlier : Earlier live [(ptr, signature), (address, key)])
    (slots : array = Core.SequencePool.headers 4)
    (size : hash.length = 20) (nonempty : 0 < signature.length) (limit : signature.length ≤ 520) :
    ∃ buffer done last, BuiltPush hash signature key ptr address array buffer s t done last := by
  by_cases short : signature.length ≤ 27
  · obtain ⟨stub, call⟩ := startInline cap h short
    obtain ⟨after, shift⟩ := inlineShift call h cap size short
    obtain ⟨done, last, point, ret⟩ := returnInline shift call h cap size nonempty short
    exact ⟨pushObject, done, last, ⟨z, out, y, x, stub, after, h, cap, point,
      .inl ⟨short, rfl, call, shift⟩⟩, ret⟩
  have large := Nat.lt_of_not_ge short
  obtain ⟨back, growth, fresh⟩ := h.growth cap earlier slots size large limit
  obtain ⟨stub, after, done, last, move, point, room, ret⟩ :=
    returnExternal growth h earlier slots size large limit
  exact ⟨signatureBuffer, done, last, ⟨z, out, y, x, stub, after, h, cap, point,
    .inr ⟨large, rfl, room, fresh, back, growth, move⟩⟩, ret⟩

/-- The builder preserves the outer caller from the helper's initial
copy through the checked return and all payload writes. -/
theorem BuiltPush.keeps
    (h : BuiltPush hash signature key ptr address array buffer s t done last) :
    CheckKeeps s.mem last.mem := by
  obtain ⟨_, _, _, _, _, _, header, _⟩ := h.path
  exact header.marker.start.start.path.keeps.trans h.pushed.returned.keeps

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
