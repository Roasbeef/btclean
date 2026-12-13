import BtcLean.Impl.ISA.RV64.EvalCharge
import BtcLean.Impl.ISA.RV64.EvalNopRoute
import BtcLean.Impl.ISA.RV64.EvalNopJump

/-!
  # The RV64 OP_NOP path to the stack check

  An OP_NOP returned by GetScriptOp charges one operation before
  dispatch. The count write misses both the interpreter and its
  read-only jump table.

  Checked claims:
  * For every counter below the limit the linked interpreter
    reaches the stack check with one additional operation.
  * The only memory update is the count slot at offset 72.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base : Word} {count : Nat}

/-- The linked counter update, range checks, active test and
OP_NOP table jump lead to the stack check at offset 460. -/
theorem nopToLimit (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (safe : DisjointRead (r 2) 1744 base coreRV64EvalScript.size)
    (tab : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m)
    (away : DisjointRead (r 2) 1744 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : DataAccess p.readable (base + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (access : Span p.readable (r 2) 1744) (write : Span p.writable (r 2) 1744)
    (aligned : (r 2).toNat % 8 = 0)
    (success : r 10 = 1) (version : r 22 = 0) (active : r 24 = -1)
    (size : (readLE m (r 2 + 320) 8 - readLE m (r 2 + 312) 8).toNat ≤ 520)
    (op : readLE m (r 2 + 204) 4 = word 97)
    (old : readLE m (r 2 + 72) 8 = word count) (room : count < 201) :
    CheckedArrives p ⟨base + 400, r, m⟩ (fun t =>
      t.pc = base + 460 ∧ t.mem = charged m (r 2) count ∧
      ∀ j, j ∉ [8, 11, 12, 13, 14, 15] → t.regs j = r j) := by
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped mapped 0 1408
  have span := region_span ex.2 fits
  have sep := region_apart safe fits
  rw [BitVec.add_zero] at code span sep
  have run : TextAccess p base body.size := ⟨ex.1, span⟩
  obtain ⟨⟨pc, a, out⟩, first, addr, val, mem, saved⟩ :=
    charge code sep access write aligned success version size op (by decide) (by decide) old
      (by omega) run
  dsimp only at addr val mem saved
  rw [ite_eq_left room] at addr
  subst pc out
  have full := mapped.afterStore 8 (word (count + 1)) (safe.storeField 72 8 (by decide))
  have now := code.afterStore 8 (word (count + 1)) (sep.storeField 72 8 (by decide))
  have table := tab.afterStore 8 (word (count + 1)) (away.storeField 72 8 (by decide))
  obtain ⟨far, exec⟩ :=
    executableWindow full ex activeCode_eq (by decide) (by decide) (by decide +kernel)
  obtain ⟨⟨pc, b, out⟩, second, addr, mem, arg, _, keep⟩ :=
    routeNop now run far exec val ((saved 24 (by decide)).trans active)
  dsimp only at addr mem arg keep
  subst pc out
  obtain ⟨area, fetch⟩ :=
    executableWindow full ex dispatch_eq (by decide) (by decide) (by decide +kernel)
  obtain ⟨t, last, dest, same, regs⟩ := jumpNop area table read arg fetch
  rw [BitVec.add_assoc] at last dest
  refine ⟨t, first.trans (second.trans last), dest, same, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j8, j11, j12, j13, j14, j15⟩ := hj
  exact (regs j j13 j14 j15).trans ((keep j (by simp [j12, j14, j15])).trans
    (saved j (by simp [j8, j11, j14, j15])))

end BtcLean.Impl.ISA.RV64.Eval
