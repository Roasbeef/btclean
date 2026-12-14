import BtcLean.Impl.ISA.X86.VerifySequencePoolService

/-!
  # Preserving the allocator and x86-64 loader state

  The client writes neither the allocator's counter nor the loader's
  relocation slot. A response for a bulk copy may only change data
  covered by client write permissions.

  Checked claims:
  * Checked instruction traces, bulk copies and releases retain the count.
  * Giving the next payload increments the count and preserves the import.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (UserPermit)
open Core.StackItems (Items withItems withRegion)
open Core.SequencePool
open VerifyWitness (sp low resume regs)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable {s t u : State} {keep : Word → Prop} {m out : Memory}
  {buf ptr array link stack base : Word} {n d cap count : Nat} {items : Items}

/-- The count agrees with the stack depth and the bulk-copy import is resolved. -/
def Supply (m : Memory) (d : Nat) : Prop :=
  issued m = d ∧ Memmove.Resolved permissions 0 move m

/-- A client frame preserving nonwritable bytes keeps the count and the import. -/
theorem Supply.frame (h : Supply m d)
    (keep : Tokenizer.Keeps (fun x => ¬permissions.writable x) m out) :
    Supply out d := by
  obtain ⟨index, image, exec, load, slot, ok⟩ := h
  refine ⟨?_, keep.mapped fixed.2 image, exec, load, (keep.read fixed.1).trans slot, ok⟩
  rw [issued, keep.read privateTag]
  exact index

/-- The count and import survive every checked instruction trace. -/
theorem Supply.path (h : Supply s.mem d) (trace : CheckedTrace permissions s t) :
    Supply t.mem d := h.frame (fun _ out => trace.frame out)

/-- A payload allocation advances the count exactly once, preserving the import. -/
theorem Supply.give (h : Supply s.mem d) (small : d ≤ 1000) :
    Supply (SequencePool.give s d).mem (d + 1) := by
  have safe : Reserved d live := fun x hx =>
    .inl (lt_of_lt_of_le (lower x hx) (by omega))
  have keep := (give_keeps safe small s).2.2.2.2
  obtain ⟨_, image, exec, load, slot, ok⟩ := h
  refine ⟨?_, keep.mapped (held (by decide +kernel)) image, exec, load,
    (keep.read (held (by decide))).trans slot, ok⟩
  change (readLE (store64 s.mem tag (word (d + 1))) tag 8).toNat = d + 1
  rw [BtcLean.Impl.Btcd.RiscV.readLE_store64, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

/-- A sized delete changes neither the count nor the import. -/
theorem Supply.delete (h : Supply s.mem d) (pc : s.pc = coreAMD64SizedDeleteBase)
    (reply : respond s = some t) : Supply t.mem d := by
  rw [deleteAt pc, Option.some.injEq] at reply
  subst t
  exact h

/-- The copy service writes only the checked writable destination. -/
theorem Supply.moved (h : Supply s.mem d)
    (via : Memmove.Via permissions keep respond move link stack buf ptr n s t) :
    Supply t.mem d := by
  obtain ⟨call, trace, ⟨pc, _, _, _, _, _, _, bound, arg, _, _, dst, _⟩, _, _, _, _,
    reply, _⟩ := via
  have eq : respond call = some (copy call) := by
    simp only [respond, pc]
    rfl
  rw [eq, Option.some.injEq] at reply
  subst t
  apply (h.path trace).frame
  intro x out
  apply ite_eq_right
  rw [arg, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  intro lt
  have can := (dst.2 _ lt).2
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at can
  exact out can

/-- Both inline and library copies preserve the count and import. -/
theorem Supply.copied (h : Supply s.mem d)
    (via : StackCopy.ViaCopy permissions keep respond base move stack buf ptr n s t) :
    Supply t.mem d := by
  unfold StackCopy.ViaCopy at via
  split at via
  · exact h.path via
  obtain ⟨back, transfer, path⟩ := via
  exact (h.moved transfer).path path

end BtcLean.Impl.ISA.X86.Verify.SequencePool
