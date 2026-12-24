import BtcLean.Impl.ISA.RV64.GoObjectCreates

/-!
  # The Go allocation of a 32-byte array called from RV64 code

  calcSignatureHash returns its digest in a new 32-byte array. It asks
  runtime.newobject for the array. The contract extends the one of a byte
  slice: the new bytes are zero.

  Checked claims:
  * From both call sites a library that serves the allocation leads to the
    instruction after the call, with a fresh cleared buffer.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {s : State}

/-- The code and data of the allocation call. -/
structure ObjectSite (p : Permissions) (m : Memory) : Prop where
  /-- The caller is loaded. -/
  main : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m
  /-- The caller is executable. -/
  text : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size
  /-- The linked jump is loaded. -/
  jump : Mapped btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline m
  /-- It is executable. -/
  jumpText : TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size
  /-- The allocation is loaded. -/
  body : Mapped btcdRV64NewObjectBase btcdRV64NewObject m
  /-- The type descriptor is loaded. -/
  type : Mapped btcdRV64SingleTypeBase btcdRV64SingleType m
  /-- It can be read. -/
  read : Span p.readable btcdRV64SingleTypeBase btcdRV64SingleType.size

/-- Either call of the allocation continues from every return. The exceptional
SINGLE case calls it at offset 84, and the ordinary case at offset 460. -/
theorem Creates.enter (make : Creates p lib H) (site : ObjectSite p s.mem) (single : Bool)
    (pc : s.pc = btcdRV64CalcSignatureHashBase + (if single then 84 else 460))
    (room : H.charge 32 ≤ H.room s.mem)
    (next : ∀ t, t.pc = btcdRV64CalcSignatureHashBase + (if single then 96 else 472) →
      ObjectReply p H s t → Served p lib post t) : Served p lib post s := by
  have run : CheckedArrives p s (fun t => t.pc = btcdRV64NewObjectBase ∧
      t.regs 1 = btcdRV64CalcSignatureHashBase + (if single then 96 else 472) ∧
      t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27 ∧
      t.regs 10 = btcdRV64SingleTypeBase ∧ t.mem = s.mem) := by
    cases single
    · have run := Execute.signingBuffer (r := s.regs) site.main site.text site.jump site.jumpText
      rwa [show btcdRV64CalcSignatureHashBase + 460 = s.pc from pc.symm] at run
    have run := Execute.signingRequest (r := s.regs) site.main site.text site.jump site.jumpText
    rwa [show btcdRV64CalcSignatureHashBase + 84 = s.pc from pc.symm] at run
  refine Served.block run fun u ⟨at_, link, sp, g, type, mem⟩ => ?_
  have call : ObjectCall p u := by
    refine ⟨at_, by rw [mem]; exact site.body, ?_, ⟨type, by rw [mem]; exact site.type⟩, site.read⟩
    rw [link]
    cases single <;> decide
  refine .call (make.ready u call (by rw [mem]; exact room))
    (make.some u call (by rw [mem]; exact room)) fun t reply => ?_
  obtain ⟨at', back⟩ := make.effect u t call reply
  refine next t (at'.trans link) ?_
  have grown := back.grown
  have fresh := back.fresh
  have kept := back.kept
  rw [mem] at grown fresh kept
  rw [sp] at kept
  exact ⟨back.stack.trans sp, back.thread.trans g, back.read, back.write, fresh, back.live,
    back.zero, grown, kept⟩

end BtcLean.Impl.ISA.RV64
