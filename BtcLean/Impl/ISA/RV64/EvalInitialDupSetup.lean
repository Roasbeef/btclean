import BtcLean.Impl.ISA.RV64.EvalDupSetup
import BtcLean.Impl.ISA.RV64.EvalInitialInherited

/-!
  # Preparing OP_DUP with null entries below the top

  Checked claims:
  * The nonempty top item supplies the linked copy reads.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {sp array buf : Word} {r regs : Nat → Word} {m : Memory}
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
variable {live : Word → Prop} {bias fn : Word} {t : State} {bytes : List UInt8}
open Payload.Sequence (Context Incoming protect protectSpan)
variable {data stop guard canary : Word}

private theorem topAddress (a : Word) (k : Nat)
    (bound : a.toNat + k < 2 ^ 64) : (a + word k).toNat = a.toNat + k := by
  have lt : k < 2 ^ 64 := lt_of_le_of_lt (Nat.le_add_left _ _) bound
  simp only [word, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt,
    Nat.mod_eq_of_lt bound]

private theorem fullSlot {i : Nat}
    (aligned : array.toNat % 16 = 0) (bound : array.toNat + 24 * (i + 1) < 2 ^ 64) :
    array + word (24 * (i + 1)) = array + word (24 * i) + 24 ∧
      array + word (24 * i) + 24 ≠ array ∧ (array + word (24 * i)).toNat % 8 = 0 := by
  have endPtr : array + word (24 * (i + 1)) = array + word (24 * i) + 24 := by
    rw [Nat.mul_succ, word, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  refine ⟨endPtr, ?_, ?_⟩
  · rw [← endPtr]
    intro eq
    have same := congrArg BitVec.toNat eq
    rw [topAddress _ _ bound] at same
    omega
  have small : array.toNat + 24 * i < 2 ^ 64 := by omega
  rw [topAddress _ _ small]
  omega

/-- When the inherited array is full, the last occupied slot
supplies every source read needed to duplicate the top item.
All earlier payloads and the entire array stay live. -/
theorem topVector {program : List UInt8} {items : StackItems.Items} {i : Nat}
    (ctx : Context p live m r bias fn sp guard canary data stop program)
    (entries : Incoming p live t.mem r items array (i + 1))
    (size : items.length = i + 1) (last : items[i]? = some (buf, bytes))
    (pos : 0 < bytes.length)
    (path : CheckedTrace p ⟨bias + coreRV64EvalScriptBase, r, m⟩ t)
    (regs : Live r sp t.regs) :
    Temporary p (protect live items array (i + 1)) (bias + coreRV64EvalScriptBase)
      t.regs t.mem (array + word (24 * i)) buf bytes array := by
  obtain ⟨contents, owned, slots⟩ := entries.contents
  obtain ⟨index, eq⟩ := List.getElem?_eq_some_iff.mp last
  have member : (buf, bytes) ∈ items := by rw [← eq]; exact List.getElem_mem index
  have payload := owned.fresh member pos
  have head := contents i index
  rw [eq] at head
  have room : 24 * i + 24 ≤ 24 * (i + 1) := by omega
  obtain ⟨endPtr, occupied, aligned⟩ := fullSlot (i := i) slots.2.2.1 slots.2.2.2.1
  have ready := ctx.prog.ready
  have copy := ctx.copy.copy
  have stack := copy.stackVec
  have top := regs.1
  have dst := regs.2.2.2.1
  have alloc := path.mapped copy.alloc.mapped copy.entry.2
  have entry := copy.entry
  rw [BitVec.add_assoc (bias + coreRV64EvalScriptBase)] at alloc entry
  refine ⟨path.mapped ready.text ready.exec.2, ready.exec, protectSpan ctx.copy.reserved.image,
    alloc, entry, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, occupied,
    (StackItems.regionSpan _ slots.2.1.1).field _ _ room, slots.1.2.1.field _ _ room,
    ?_, ?_, head, ?_, payload.1.2.1, ?_⟩
  all_goals try simp only [top, dst]
  · exact protectSpan ctx.env.caller
  · exact ctx.prog.write
  · exact Payload.callerAligned ctx.env.aligned
  · exact protectSpan stack.1
  · exact stack.2.1
  · exact stack.2.2.2.1
  · exact ctx.copy.reserved.away.flip
  · have h := entries.header
    rw [size, endPtr] at h
    exact h
  · exact aligned
  · exact (slots.apart (StackItems.prior _ ctx.env.caller)).flip.field _ _ room
  · exact (owned.span member).mono fun _ h => .inl h
  exact (payload.apart ctx.env.caller).flip

end BtcLean.Impl.ISA.RV64.Eval.Dup
