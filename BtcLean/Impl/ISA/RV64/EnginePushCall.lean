import BtcLean.Impl.ISA.RV64.EnginePair
import BtcLean.Impl.ISA.PushOnlyImages

/-!
  # Reaching the RV64 push-only helper

  The constructor saves its engine and reloads the flags before
  testing the locking script. With SIGPUSHONLY off, a nonzero
  hash pointer requires a check of the selected unlocking script.

  Checked claims:
  * P2SH reaches the template test with the original flag word.
  * The matching path loads all three words of the selected slice
    and calls the linked push-only helper.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r args : Nat → Word} {live : Word → Prop}
  {sp vm script len cap : Word} {sig pk : List UInt8}

/-- The engine flags select the P2SH template check after
the engine pointer is saved in the constructor frame. -/
theorem reachHash (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead sp 296 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (write : Span p.writable sp 296) (top : sp.toNat % 8 = 0)
    (flag : DataAccess p.readable vm 4) (apart : DisjointRead sp 296 vm 4)
    (stack : r 2 = sp) (dst : r 5 = vm)
    (word : readLE m vm 4 = r 6)
    (clean : r 6 &&& 32 = 0) (push : r 6 &&& 1024 = 0) (active : r 6 &&& 1 ≠ 0) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 374, r, m⟩ (fun t =>
      t.pc = btcdRV64NewEngineBase + 500 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 6 &&& 1024 = 0 ∧ t.mem = storeLE 8 m (sp + 192) vm) := by
  rv_block mapped
  rw [clean, ite_eq_left (by decide)]
  rv_block mapped
  simp only [stack, dst, store64]
  refine ⟨Spend.rvSlot write top (by decide) (by decide) (by decide), ?_⟩
  have localWrite : Framed m (storeLE 8 m (sp + 192) vm) sp 296 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have current := localWrite.mapped safe mapped
  rv_block current
  rw [push, ite_eq_left (by decide)]
  rv_block current
  rw [dst, localWrite _ _ apart, word]
  refine ⟨flag, ?_⟩
  rw [ite_eq_right (fun h => active (beq_iff_eq.mp h))]
  exact ⟨_, .refl, rfl, stack, rfl, push, rfl⟩

/-- A matching locking script leads to the linked push-only test
on the unlocking slice with return address at offset 582. -/
theorem callPushOnly (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (access : Span p.readable sp 296) (top : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (ptr : r 13 ≠ 0) (push : r 6 &&& 1024 = 0)
    (saved : Spills m sp args script len cap) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 558, r, m⟩ (fun t =>
      t.pc = btcdRV64PushOnlyBase ∧ t.regs 1 = btcdRV64NewEngineBase + 582 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = script ∧ t.regs 11 = len ∧
      t.regs 12 = cap ∧ t.mem = m) := by
  rv_block mapped
  rw [ite_eq_right (fun h => ptr (beq_iff_eq.mp h))]
  rv_block mapped
  rw [push, ite_eq_right (by decide)]
  rv_block mapped
  simp only [stack]
  iterate 3 refine ⟨Spend.rvSlot access top (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, stack, rfl, saved.ptr, saved.length, saved.capacity, rfl⟩

end BtcLean.Impl.ISA.RV64.NewEngine
