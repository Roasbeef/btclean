import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # RV64 calls through the Go linker trampolines

  The linked tokenizer calls out of range of a single JAL. The first
  target is a pair of instructions in another symbol. The call contract
  can start at the runtime entry only after checking that pair.

  Checked claims:
  * The four trampolines enter the pinned runtime functions without
    changing memory, the return address or any register other than x31.
-/

namespace BtcLean.Impl.ISA.RV64.Trampoline

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages

/-- The jump reaches the real entry, preserving the caller's link and
arguments. Only the linker's temporary register may change. -/
def Enters (src dst : Word) (m : Memory) : Prop :=
  ∀ r, Arrives ⟨src, r, m⟩ (fun t =>
    t.pc = dst ∧ t.mem = m ∧ ∀ i, i ≠ 31 → t.regs i = r i)

/-- The linked gcWriteBarrier2 trampoline reaches the pinned runtime entry. -/
theorem gcWriteBarrier2 {m : Memory}
    (mapped : Text.Mapped btcdRV64GCWriteBarrier2TrampolineBase
      btcdRV64GCWriteBarrier2Trampoline m) :
    Enters btcdRV64GCWriteBarrier2TrampolineBase btcdRV64GCWriteBarrier2Base m := by
  intro r
  change Arrives ⟨btcdRV64GCWriteBarrier2TrampolineBase + 0#64, r, m⟩ _
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, fun i h => by simp [put_apply, h]⟩

/-- The linked gcWriteBarrier3 trampoline reaches the pinned runtime entry. -/
theorem gcWriteBarrier3 {m : Memory}
    (mapped : Text.Mapped btcdRV64GCWriteBarrier3TrampolineBase
      btcdRV64GCWriteBarrier3Trampoline m) :
    Enters btcdRV64GCWriteBarrier3TrampolineBase btcdRV64GCWriteBarrier3Base m := by
  intro r
  change Arrives ⟨btcdRV64GCWriteBarrier3TrampolineBase + 0#64, r, m⟩ _
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, fun i h => by simp [put_apply, h]⟩

/-- The linked concatstring4 trampoline reaches the pinned runtime entry. -/
theorem concatstring4 {m : Memory}
    (mapped : Text.Mapped btcdRV64ConcatString4TrampolineBase
      btcdRV64ConcatString4Trampoline m) :
    Enters btcdRV64ConcatString4TrampolineBase btcdRV64ConcatString4Base m := by
  intro r
  change Arrives ⟨btcdRV64ConcatString4TrampolineBase + 0#64, r, m⟩ _
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, fun i h => by simp [put_apply, h]⟩

/-- The linked convT trampoline reaches the pinned runtime entry. -/
theorem convT {m : Memory}
    (mapped : Text.Mapped btcdRV64ConvTTrampolineBase
      btcdRV64ConvTTrampoline m) :
    Enters btcdRV64ConvTTrampolineBase btcdRV64ConvTBase m := by
  intro r
  change Arrives ⟨btcdRV64ConvTTrampolineBase + 0#64, r, m⟩ _
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, fun i h => by simp [put_apply, h]⟩

end BtcLean.Impl.ISA.RV64.Trampoline
