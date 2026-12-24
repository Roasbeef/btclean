import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.RV64.ExecuteSigningBuffer
import BtcLean.Impl.ISA.RV64.ExecuteSigningSingle
import BtcLean.Impl.ISA.RV64.GoSlice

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

/-- The entry condition of the allocation of one digest. -/
structure ObjectCall (p : Permissions) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = btcdRV64NewObjectBase
  /-- The entry bytes are loaded. -/
  loaded : Mapped btcdRV64NewObjectBase btcdRV64NewObject s.mem
  /-- The return address is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The type is the linked descriptor of a 32-byte array. -/
  type : s.regs 10 = btcdRV64SingleTypeBase ∧
    Mapped btcdRV64SingleTypeBase btcdRV64SingleType s.mem
  /-- The descriptor can be read. -/
  read : Span p.readable btcdRV64SingleTypeBase btcdRV64SingleType.size

/-- The result of the allocation. Execution also resumes at the link. -/
structure ObjectReply (p : Permissions) (H : GoHeap) (s t : State) : Prop where
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = s.regs 2
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = s.regs 27
  /-- The buffer can be read. -/
  read : Span p.readable (t.regs 10) 32
  /-- The buffer can be written. -/
  write : Span p.writable (t.regs 10) 32
  /-- The buffer was free. -/
  fresh : ∀ i, i < 32 → ¬H.live s.mem (t.regs 10 + word i)
  /-- The buffer is now in use. -/
  live : ∀ i, i < 32 → H.live t.mem (t.regs 10 + word i)
  /-- The new bytes are zero. -/
  zero : ∀ i, i < 32 → t.mem (t.regs 10 + word i) = 0
  /-- The bytes in use stay in use, and the room shrinks by the charge. -/
  grown : H.Grown (H.charge 32) s.mem t.mem
  /-- Bytes in use outside the records and the unused stack are unchanged. -/
  kept : ∀ x, H.Safe (s.regs 2) s.mem x → t.mem x = s.mem x

/-- The library serves every allocation of a digest for which there is room. -/
structure Creates (p : Permissions) (lib : Library) (H : GoHeap) : Prop where
  /-- An admitted call may be made. -/
  ready : ∀ s, ObjectCall p s → H.charge 32 ≤ H.room s.mem → lib.ready s
  /-- It has a reply. -/
  some : ∀ s, ObjectCall p s → H.charge 32 ≤ H.room s.mem → ∃ t, lib.reply s t
  /-- Every reply returns a fresh cleared buffer. -/
  effect : ∀ s t, ObjectCall p s → lib.reply s t → t.pc = s.regs 1 ∧ ObjectReply p H s t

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
