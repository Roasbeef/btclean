import BtcLean.Impl.ISA.RV64.VerifyBothNullConsume
import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultSelect

/-!
  # Consuming a signature and a null RV64 key

  The null key moves the stack end without a release. The interpreter then
  frees the signature at its exact size and selects the false vector.

  Checked claims:
  * One sized delete separates the helper return from the Boolean choice.
  * The selected false item takes the original first slot.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access writable)
open VerifyWitness (sp away)
open Tokenizer (word)
open Verify (child)
open Core.SequencePool (headers payload)
open Core.StackItems (prior)
open TokenizerImages (coreRV64SizedDeleteBase)

set_option maxRecDepth 65536

variable {hash signature : List UInt8} {m : Memory} {r : Nat → Word} {ptr array : Word}
  {v : State} {ctx : LoopFrame}

/-- After the null key, both stack bounds are already in registers. The pop
loads the signature's pointer and capacity for its sized delete. -/
theorem releaseLoadedSignature
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript (signatureOnly m array))
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (head : r 9 = sp + 56) (bottom : r 13 = array) (endAt : r 15 = array + 24)
    (slots : Span permissions.readable array 96) (align : array.toNat % 8 = 0)
    (gap : DisjointRead (sp + 64) 8 array 96)
    (item : Core.Output.Holds m array ptr (ptr + word signature.length) signature)
    (nz : ptr ≠ 0) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7402, r, signatureOnly m array⟩
      (fun call =>
        call.pc = coreRV64SizedDeleteBase ∧ call.regs 1 = coreRV64EvalScriptBase + 7438 ∧
        call.regs 10 = ptr ∧ call.regs 11 = word signature.length ∧
        DepthRegs r call.regs ∧ call.mem = emptyItems m array) := by
  rv_window mapped ex
  rw [endAt, bottom, ite_eq_left (by simp)]
  rv_window mapped ex
  rw [head, endAt, BitVec.add_assoc, show (24 : Word) + -24 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨⟨align, by simpa using slots.field 0 8 (by decide)⟩, ?_⟩
  refine resumeStore ex ⟨by decide, writable (by decide) (by decide)⟩ mapped ?_
  intro changed
  rv_window changed ex
  have firstGap : DisjointRead (sp + 64) 8 array 8 := by
    simpa using gap.field 0 8 (by decide)
  have arg : readLE (signatureOnly m array) array 8 = ptr :=
    (firstGap.read_store _ _).trans item.1.1
  rw [arg, ite_eq_right (by simpa only [beq_iff_eq] using nz)]
  rv_window changed ex
  rw [endAt, BitVec.add_assoc, show (24 : Word) + -8 = 16 from rfl]
  refine ⟨Spend.rvSlot slots align (by decide) (by decide) (by decide), ?_⟩
  erw [(gap.field 16 8 (by decide)).read_store, signatureOnly,
    (gap.field 16 8 (by decide)).read_store, item.1.2.2, BitVec.add_comm ptr,
    BitVec.add_sub_cancel]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ⟨?_, rfl⟩, emptyItems_signatureOnly⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- With a null key and a nonempty signature, the interpreter performs one
delete and selects the empty Boolean for the first stack slot. -/
theorem VectorFramedResult.selectZeroKey
    (entry : VectorFramedResult hash signature [] (payload 0) 0 (headers 4) false v ctx)
    (size : hash.length = 20) (signed : signature ≠ []) :
    ∃ x w, ZeroKeySelectedFalse signature v x w := by
  obtain ⟨_, dst, _, regs⟩ := entry.active.regs
  have top := regs.1.1
  have head := regs.1.2.2.2.1.trans dst
  obtain ⟨contents, owned, slots⟩ := entry.active.store.contents
  have pos := List.length_pos_of_ne_nil signed
  have gap : DisjointRead (sp + 64) 8 (headers 4) 96 :=
    (slots.apart (prior _ (ctx.span (by decide)))).flip
  have sig := (owned.fresh (ptr := payload 0) (by simp) pos).1.1
  obtain ⟨image, ex⟩ := entry.active.image.interpreter size
  obtain ⟨a, path, pc, bottom, endAt, keep, mem⟩ :=
    skipNullKey image ex entry.success head entry.active.store.header slots.1.2.1 (by decide)
      contents.tail.head.1.1
  rw [← entry.pc] at path
  have mapped := path.mapped image ex.2
  rw [mem] at mapped
  obtain ⟨b, steps, target, link, buf, len, hold, same⟩ :=
    releaseLoadedSignature mapped ex ((keep.1 9 (by decide)).trans head) bottom endAt
      slots.1.2.1 (by decide) gap contents.head sig
  rw [← pc, ← mem] at steps
  have release := entry.active.image.deleteAt (length := signature.length) size
    (path.trans steps) target link (by decide)
    ((hold.1 2 (by decide)).trans ((keep.1 2 (by decide)).trans top)) buf sig len
  have live := keep.trans hold
  have header : Core.Output.Header b.mem (sp + 56) (headers 4) (headers 4) (headers 4 + 96) := by
    rw [same, emptyItems]
    exact entry.active.store.header.setFinish _
  have value : readLE b.mem (child sp + 202) 1 = if false then 1 else 0 := by
    rw [same, emptyItems, store64, DisjointRead.read_store (away (by decide))]
    exact entry.byte
  obtain ⟨loaded, _⟩ := (release.image entry.active.image).interpreter size
  obtain ⟨w, test, loc, dest, source, count, preserved, post⟩ :=
    selectResult (r := b.regs) false (by simp) loaded ex ((live.1 2 (by decide)).trans top)
      ((live.1 9 (by decide)).trans head) value header
  rw [← link] at test
  refine ⟨_, w, ?_, test, loc, dest, source, count, live.trans preserved, post.trans same⟩
  rw [ZeroKeyRemoval, ite_eq_right signed]
  exact ⟨v, .refl, release⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
