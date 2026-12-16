import BtcLean.Impl.ISA.RV64.ExecuteSigningHashAllocate

/-!
  # Calling Reset on the allocated digest

  Checked claims:
  * The caller saves x10 and links through the installed trampoline.
  * A clear mode byte selects the 256-bit initialization.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The driver spills the returned pointer and calls the linked
digest Reset method with the same receiver and return link +100. -/
theorem enterReset (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (tramp : Mapped btcdRV64ShaResetTrampolineBase btcdRV64ShaResetTrampoline m)
    (tex : TextAccess p btcdRV64ShaResetTrampolineBase btcdRV64ShaResetTrampoline.size)
    (safe : DisjointRead (sp + 96) 8 btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (clear : DisjointRead (sp + 96) 8 btcdRV64ShaResetTrampolineBase
      btcdRV64ShaResetTrampoline.size)
    (write : DataAccess p.writable (sp + 96) 8) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 94, r, m⟩ (fun t =>
      t.pc = btcdRV64ShaResetBase ∧ t.regs 1 = btcdRV64DoubleHashRawBase + 100 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
      t.mem = storeLE 8 m (sp + 96) (r 10)) := by
  rv_block mapped
  rw [top]
  refine ⟨write, ?_⟩
  have saved := mapped.afterStore 8 (r 10) safe
  have target := tramp.afterStore 8 (r 10) clear
  rv_block saved
  change CheckedArrives p ⟨btcdRV64ShaResetTrampolineBase, _, _⟩ _
  rv_block target
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl⟩

/-- The zero byte at digest offset 112 selects the SHA-256 words. -/
theorem reset256 (mapped : Mapped btcdRV64ShaResetBase btcdRV64ShaReset m)
    (ex : TextAccess p btcdRV64ShaResetBase btcdRV64ShaReset.size)
    (read : DataAccess p.readable (r 10 + 112) 1)
    (zero : readLE m (r 10 + 112) 1 = 0) :
    CheckedArrives p ⟨btcdRV64ShaResetBase, r, m⟩ (fun t =>
      t.pc = btcdRV64ShaResetBase + 108 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧
      t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.mem = m) := by
  rv_block mapped
  rw [zero]
  exact ⟨read, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
