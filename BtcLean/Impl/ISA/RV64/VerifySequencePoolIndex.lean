import BtcLean.Impl.ISA.RV64.VerifySequencePoolSpace

/-!
  # Preserving the depth outside stack allocations

  Both insertion paths can invoke the same external move function.
  A move writes just its checked destination, which cannot contain
  the allocator word. Reader replacement can also retire old storage.

  Checked claims:
  * Copies and deletes preserve the allocator index.
  * Each reached read leaves the buffer selected by the maximum
    of the previous capacity and current length.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems)

open SequencePool
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.EvalImages
open VerifyWitness (allocate)
open Eval.Numeric (ViaNew)

variable {keep live : Word → Prop} {s t u : State} {top ptr link : Word}
  {d n count cap : Nat}

open Eval.Payload.Spare (ViaCopy)
open Eval.Payload.Sequence (Point Reached Edge Place)

variable {items : Items} {sp dst src buf array old base : Word}

/-- Only the writable destination is affected by a move. -/
theorem moved (path : Memmove.Via permissions keep respond 0x5300 link sp src dst n s t) :
    index t.mem = index s.mem := by
  obtain ⟨call, run, ⟨pc, _, _, _, _, bound, arg, _, _, writable, _⟩,
    _, _, _, _, reply, _⟩ := path
  rw [respond, ite_eq_left pc] at reply
  cases Option.some.inj reply
  have size : (call.regs 12).toNat = n := by rw [arg, sizeWord (by omega)]
  have keep : Tokenizer.Keeps (fun x => ¬permissions.writable x) call.mem (move call).mem := by
    intro a away
    dsimp only [move]
    rw [size]
    apply ite_eq_right
    intro hit
    have written := writable.2 _ hit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at written
    exact away written
  exact (congrArg BitVec.toNat (keep.read (privateTag.mono fun _ h => h.2))).trans (unchanged run)

/-- Both the inline and the library stack-copy paths preserve the index. -/
theorem copied (path : StackCopy.ViaCopy permissions keep respond base 0x5300 sp buf ptr n s t) :
    index t.mem = index s.mem := by
  rw [StackCopy.ViaCopy] at path
  split at path
  · exact unchanged path
  exact moved path

/-- The equivalent copy with spare room also preserves the index. -/
theorem copiedSpare (path : ViaCopy permissions keep respond base 0x5300 sp buf ptr n s t) :
    index t.mem = index s.mem := by
  rw [ViaCopy] at path
  split at path
  · exact unchanged path
  obtain ⟨_, movePath, tail⟩ := path
  exact (unchanged tail).trans (moved movePath)

/-- A reached sized delete leaves the private word untouched. -/
theorem deleted (pc : s.pc = coreRV64SizedDeleteBase) (reply : respond s = some t) :
    index t.mem = index s.mem := by
  rw [atDelete pc] at reply
  cases Option.some.inj reply
  rfl

/-- Reader retirement permits both null and non-null old storage. -/
theorem readerRelease (path : GetOp.ViaRelease permissions keep respond coreRV64GetOpBase
    sp old cap ptr n s t) : index t.mem = index s.mem := by
  rw [GetOp.ViaRelease] at path
  split at path
  · exact unchanged path
  obtain ⟨call, back, run, pc, _, _, _, _, _, _, reply, _, _, tail⟩ := path
  exact (unchanged tail).trans ((deleted pc reply).trans (unchanged run))

/-- Both reuse and replacement end with the buffer for the exact
new capacity and preserve the depth recorded by the last push. -/
theorem read (path : Eval.Payload.Sequence.Read permissions keep respond coreRV64EvalScriptBase
    sp (reader cap) cap dst n s t) (size : n ≤ 520) :
    dst = reader (max cap n) ∧ index t.mem = index s.mem := by
  obtain ⟨_, start, _, step⟩ := path
  rw [Eval.Payload.SecondPath] at step
  split at step
  · rename_i fits
    obtain ⟨addr, _, _, run, _, ret⟩ := step
    rw [max_eq_left fits]
    exact ⟨addr, (unchanged (run.tail ret)).trans (unchanged start)⟩
  rename_i large
  obtain ⟨⟨before, ⟨_, back, path, release⟩, _, ret⟩, _⟩ := step
  obtain ⟨addr, same⟩ := readerAddress path size
  rw [max_eq_right (by omega : cap ≤ n)]
  have last := unchanged (s := before) (t := t) (.tail .refl ret)
  exact ⟨addr, last.trans ((readerRelease release).trans (same.trans (unchanged start)))⟩

end BtcLean.Impl.ISA.RV64.VerifySequencePool
