import BtcLean.Impl.ISA.X86.PayToHashRestoreAny
import BtcLean.Impl.ISA.X86.TapStartList

/-!
  # The runtime gives the longer list of scripts for a tapscript on x86-64

  Checked claim: `tapListed`: from the call of growslice every run puts the tapscript
  at the end of a new list of scripts. Then it asks SetStack for the items below the
  tapscript.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine Grows Image engineWrites grow_call tables texts)
open BtcLean.Impl.ISA.X86.WitnessTree (entered leafed)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {sp g link vm main wit cap data room o : Word} {depth d k len : Nat} {I : Word → Prop}
  {start m : Memory} {s : State} {v : Setup}

/-- The function appends the tapscript and asks for the items below it. -/
theorem tapListed (image : Image p I start)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (grows : Grows p lib H d)
    (b : Stage p H layout (engineWrites vm main) sp g depth I start m
      (leafed data (word len) room k (entered link vm wit cap)) 0 m)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I m vm main (v.tapFields main o))
    (deep : 8 + d ≤ depth) (at_ : Enters btcdAMD64GrowSliceBase (here + word 3590) sp g m s)
    (r0 : s.regs 0 = v.list) (size : s.regs 3 = word 3 ∧ s.regs 1 = word 2 ∧ s.regs 7 = 1)
    (type : s.regs 6 = GoElement.bytes.base)
    (old : Source p H ⟨sp, depth, layout.top⟩ m v.list 48) (rich : H.charge 96 ≤ H.room m) :
    Served p lib (fun u => ∃ q new,
      Stage p H layout (engineWrites vm main) sp g depth I start m
        (leafed data (word len) room k (entered link vm wit cap)) (H.charge 96) q ∧
      Engine p H ⟨sp, depth, layout.top⟩ I q vm main
        (({ v with list := new, count := 3, limit := 4 } : Setup).tapFields main o) ∧
      Enters btcdAMD64SetStackBase (here + word 3775) sp g q u ∧
      (u.regs 0 = vm + 288 ∧ u.regs 3 = wit ∧ u.regs 1 = word (k - 2)) ∧
      RV64.NewEngine.SliceAt q (new + 48) data (word len) room ∧ New p H new 96 m q ∧
      new.toNat % 8 = 0) s := by
  have user := image.user
  have grow := image.code (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice) (by simp [texts])
  have known := image.data (GoElement.bytes.base, GoElement.bytes.image) (by simp [tables])
  have mine : ∀ r ∈ PayToHash.movedWords vm, r ∈ engineWrites vm main :=
    fun _ => List.mem_append_left _
  refine grow_call grows b.kept at_ grow deep (by decide) known r0
    size type old (by omega) (of_decide_eq_true rfl)
    (by decide) fun u run h u3 u1 own new even _ => ?_
  have gap := new.clear e.whole
  have b := b.turn h
  refine .block (tapLists b (e.kept h) mine code user image.opcodes run rfl u3 u1 own)
    fun w ⟨run, b, e, own, args⟩ => ?_
  exact .block (tapAppends b e mine code user image.opcodes (by omega) run args own new.free gap)
    fun x ⟨q, b, e, at_, args, header, own⟩ =>
      .done ⟨q, u.regs 0, by simpa using b, e, at_, args, header, .of_owned own new.free, even⟩

end BtcLean.Impl.ISA.X86.WitnessStart
