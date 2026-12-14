import BtcLean.Impl.ISA.RV64.ExecuteVerifierTail
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigLoop

/-!
  # The exact RV64 signature result clear

  Checked claims:
  * Both exits write all 288 bytes in the returned object.
  * The loop keeps the error, stack, thread and source pointer.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- The constructor issues four groups and the final four stores.
The traversed pointer meets the end pointer at exactly 256 bytes. -/
theorem zeroVerifierRegion
    (mapped : Mapped btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier s.mem)
    (ex : TextAccess p btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)
    (safe : DisjointRead sp 288 btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)
    (write : Span p.writable sp 288) (aligned : sp.toNat % 8 = 0)
    (ok : Bool) (pc : s.pc = btcdRV64NewBaseSigVerifierBase + (if ok then 370 else 294))
    (ptr : s.regs 5 = sp) (stop : (if ok then s.regs 7 else s.regs 6) = sp + word 256) :
    CheckedArrives p s (fun t =>
      t.pc = btcdRV64NewBaseSigVerifierBase + (if ok then 426 else 350) ∧
      t.mem = verifierBlank s.mem sp 36 ∧ ZeroRegs s.regs t.regs) := by
  let P (i : Nat) (u : State) :=
    u.pc = (if i < 4 then s.pc else
      btcdRV64NewBaseSigVerifierBase + (if ok then 410 else 334)) ∧
    u.mem = verifierBlank s.mem sp (8 * i) ∧
    u.regs 5 = sp + word (64 * i) ∧ ZeroRegs s.regs u.regs
  have init : P 0 s := by
    refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [ptr, word]
  have step (i : Nat) (hi : i < 4) (u : State) (point : P i u) :
      CheckedArrives p u (P (i + 1)) := by
    obtain ⟨site, mem, dst, reg⟩ := point
    rw [ite_eq_left hi, pc] at site
    have frame : Framed s.mem u.mem sp 288 := by
      rw [mem]
      exact verifierBlank_framed _ _ _ (by omega)
    have fit : 64 * i + 64 ≤ 288 := by omega
    have atPtr : (sp + word (64 * i)).toNat % 8 = 0 := by
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega
    obtain ⟨v, trace, branch, heap, next, regs⟩ :=
      zeroVerifierGroup (frame.mapped safe mapped) ex (safe.storeField _ _ fit)
        (write.field _ _ fit) atPtr dst ok
    rw [← site] at trace
    have inc : word (64 * i) + 64 = word (64 * (i + 1)) := by
      rw [Nat.mul_succ, word, word, BitVec.ofNat_add]
      rfl
    refine ⟨v, trace, ?_, ?_, ?_, reg.trans regs⟩
    · simp only [branch, reg.2.2.1, reg.2.2.2.1, stop, BitVec.add_assoc, inc, pc,
        Core.Copy.ptr_eq sp (n := 256) (i := 64 * (i + 1)) (by decide) (by omega)]
      split <;> rename_i h
      · rw [ite_eq_right (show ¬ i + 1 < 4 by omega)]
      rw [ite_eq_left (show i + 1 < 4 by omega)]
    · rw [heap, mem, show 64 * i = 8 * (8 * i) by omega, verifierBlank_append,
        Nat.mul_succ]
    rw [next, BitVec.add_assoc, inc]
  obtain ⟨u, path, after, mem, dst, reg⟩ :=
    Core.Copy.run (n := 4) (rel := CheckedStep p) P s init step
  have frame : Framed s.mem u.mem sp 288 := by
    rw [mem]
    exact verifierBlank_framed _ _ _ (by decide)
  have atPtr : (sp + word 256).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  obtain ⟨v, trace, done, heap, regs⟩ :=
    zeroVerifierTail (frame.mapped safe mapped) ex (safe.storeField 256 32 (by decide))
      (write.field 256 32 (by decide)) atPtr dst ok
  rw [ite_eq_right (by decide)] at after
  rw [← after] at trace
  refine ⟨v, path.trans trace, done, ?_, regs.symm ▸ reg⟩
  rw [heap, mem]
  exact verifierBlank_append _ _ 32 4

end BtcLean.Impl.ISA.RV64.Execute
