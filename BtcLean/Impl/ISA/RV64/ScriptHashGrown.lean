import BtcLean.Impl.ISA.RV64.GrowList
import BtcLean.Impl.ISA.RV64.ScriptHashSaveRun

/-!
  # The frame of the caller after growslice on RV64

  growslice may use the unused stack and the argument space of its caller.

  Checked claims:
  * A reply for the script list is a step of the caller's stack area.
  * The caller keeps the words of its frame above the argument space, and its
    saved return address.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g : Word} {I : Word → Prop} {s t : State}

/-- A reply of growslice is a step of the caller. -/
theorem grownStep (f : GoFrame p H a g I s.mem s.mem) (slots : 48 ≤ a.top)
    (stack : s.regs 2 = a.sp) (reply : GrowListReply p H s t) :
    StackArea.Step H a (H.charge 96) s.mem t.mem ∧
      ∀ off, off = 0 ∨ 48 ≤ off → off + 8 ≤ a.top →
        readLE t.mem (a.sp + word off) 8 = readLE s.mem (a.sp + word off) 8 := by
  have keep : StackArea.Step H ⟨a.sp, a.depth, 48⟩ (H.charge 96) s.mem t.mem := by
    have view := f.enter (d := a.depth) (top := 48) le_rfl slots
    refine ⟨reply.grown, fun x safe off => reply.kept x (by rw [stack]; exact safe) ?_⟩
    rw [stack]
    exact view.held.off_high off (le_refl 48)
  refine ⟨⟨keep.grown, fun x safe off => keep.kept x safe ?_⟩, fun off low fits => ?_⟩
  · unfold StackArea.Off at off ⊢
    dsimp only
    omega
  rcases low with rfl | low
  · refine Taproot.read_kept (P := fun x => ∃ i, i < 8 ∧ x = a.sp + word i) ?_
      ⟨(f.held.high (off := 0) (n := 8) f.held.read (by omega)).1,
        fun i hi => ⟨i, hi, by simp [word]⟩⟩
    rintro x ⟨i, hi, rfl⟩
    refine reply.kept _ (by rw [stack]; exact f.used.area.2 i (by omega)) ?_
    have := a.sp.isLt
    rw [stack, word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  exact frameKept f keep low fits

end BtcLean.Impl.ISA.RV64.ScriptHash
