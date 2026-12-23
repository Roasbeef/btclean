import BtcLean.Impl.ISA.RV64.VerifyOverItem
import BtcLean.Impl.ISA.RV64.VerifyStackReturn

/-!
  # The RV64 unlock failure branch with a populated stack

  Checked claims:
  * A false unlocking return branches directly to cleanup.
  * The caller saves and protected reads survive the call.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.TruncatedSuffix

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {s t : State} {r : Nat → Word}
  {base sp guard canary a : Word} {live : Word → Prop} {k : Nat}

/-- A false unlocking return skips the saved copy and reaches the
main stack destructor with a zero verdict and unchanged memory. -/
theorem failedUnlock {regs : Nat → Word} (mapped : Text.Mapped base truthCode m)
    (live : Live r sp guard regs) (no : regs 10 = 0) (ex : TextAccess p base truthCode.size) :
    CheckedArrives p ⟨base + 224, regs, m⟩ (fun t =>
      t.pc = base + 424 ∧ Leaving r sp guard 0 t.regs ∧ t.mem = m) := by
  obtain ⟨top, gp, tp, _, _, _, _, _, key⟩ := live
  rv_block mapped
  rw [no, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, ⟨top, gp, tp, key, rfl⟩, rfl⟩

/-- All live reads outside the verifier, interpreter, helper and
optional status retain the values at the first interpreter entry. -/
theorem readAfterUnlock (call : EvalCall base sp guard r 224 (r 10) 216 s)
    (effects : Eval.Copy.OutsideReads live s.regs (child sp) s.mem t.mem)
    (span : Span live a k) (below : DisjointRead (child sp + -112) 112 a k)
    (away : Outside sp (r 15) a k) : readLE t.mem a k = readLE s.mem a k := by
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := call
  have fields : Fields sp (r 15) s.regs := ⟨.inl data, status⟩
  apply Eq.trans _ (Eval.result_read _ (fields.outside away))
  apply effects _ _ span below away.2.1
  · rw [dst]
    exact away.1.storeField 56 24 (by decide)
  rw [status]
  exact away.2.2

/-- The verifier's saved registers stay intact across the unlocking call. -/
theorem frameAfterUnlock (env : Environment p s.mem base sp (r 15) guard canary)
    {site : Word} (call : EvalCall site sp guard r 224 (r 10) 216 s)
    (span : Span live sp 720)
    (effects : Eval.Copy.OutsideReads live s.regs (child sp) s.mem t.mem)
    (below : DisjointRead (child sp + -112) 112 sp 720)
    (saved : Saved s.mem sp canary r) :
    Saved t.mem sp canary r := by
  obtain ⟨_, _, dst, _, _, _, _, data, status, _⟩ := call
  have fields : Fields sp (r 15) s.regs := ⟨.inl data, status⟩
  have keep (off : Word) (hi : off.toNat + 8 ≤ 720)
      (area : 600 ≤ off.toNat) :
      readLE t.mem (sp + off) 8 = readLE s.mem (sp + off) 8 := by
    apply Eq.trans _ (env.resultWord fields off hi (by omega))
    apply effects
    · simpa using span.field off.toNat 8 hi
    · simpa using below.field off.toNat 8 hi
    · simpa using (child_apart sp).field off.toNat 8 hi
    · rw [dst]
      apply DisjointRead.atOffsets
      intro i
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have bound := i.isLt
      change 24 ≤ (2 ^ 64 - 56 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
      omega
    · rw [status]
      intro nz
      simpa using (env.status nz).2.1.field off.toNat 8 hi
  exact saved.after fun off lo hi => keep off hi lo

end BtcLean.Impl.ISA.RV64.Verify.TruncatedSuffix
