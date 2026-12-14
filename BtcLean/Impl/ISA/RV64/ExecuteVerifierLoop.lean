import BtcLean.Impl.ISA.RV64.ExecuteVerifierMove

/-!
  # Copying the complete RV64 signature verifier

  Checked claims:
  * Four checked back edges and the tail cover all 36 words at either site.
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

variable {src dst site : Word}

/-- Consecutive groups produce the same memory as one longer copy. -/
theorem copyVerifier_append (m : Memory) (src dst : Word) (n k : Nat) :
    copyVerifier (copyVerifier m src dst n) (src + word (8 * n)) (dst + word (8 * n)) k =
      copyVerifier m src dst (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copyVerifier, ih, ← Nat.add_assoc, copyVerifier]
    simp only [word, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]

private theorem groupAligned {ptr : Word} (aligned : ptr.toNat % 8 = 0) (i : Nat) :
    (ptr + word (64 * i)).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- Four passes of the loop copy 256 bytes, and the tail copies the last 32.
The checked trace preserves the two error registers and stack pointer. -/
theorem moveLoop (mapped : Mapped site moveCode s.mem)
    (ex : TextAccess p site moveCode.size)
    (safe : DisjointRead dst 288 site moveCode.size)
    (read : Span p.readable src 288) (write : Span p.writable dst 288)
    (a : src.toNat % 8 = 0) (b : dst.toNat % 8 = 0)
    (pc : s.pc = site) (fromPtr : s.regs 8 = src) (toPtr : s.regs 7 = dst)
    (stop : s.regs 6 = src + word 256) :
    CheckedArrives p s (fun t => t.pc = site + 108 ∧
      t.mem = copyVerifier s.mem src dst 36 ∧ SignatureRegs s.regs t.regs) := by
  let P (i : Nat) (u : State) :=
    u.pc = (if i < 4 then site else site + 76) ∧
    u.mem = copyVerifier s.mem src dst (8 * i) ∧
    u.regs 8 = src + word (64 * i) ∧ u.regs 7 = dst + word (64 * i) ∧
    u.regs 6 = src + word 256 ∧ SignatureRegs s.regs u.regs
  have init : P 0 s := by
    refine ⟨pc, rfl, ?_, ?_, stop, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
      simp [fromPtr, toPtr, word]
  have step (i : Nat) (hi : i < 4) (u : State) (point : P i u) :
      CheckedArrives p u (P (i + 1)) := by
    obtain ⟨atPC, mem, fromPtr, toPtr, stop, reg⟩ := point
    rw [ite_eq_left hi] at atPC
    have frame : Framed s.mem u.mem dst 288 := by
      rw [mem]
      exact copyVerifier_span _ _ _ _ 36 (by omega) (by decide)
    have fit : 64 * i + 64 ≤ 288 := by omega
    obtain ⟨v, trace, branch, x, z, keep, regs, heap⟩ :=
      moveGroup (frame.mapped safe mapped) ex (safe.storeField _ _ fit)
        (read.field _ _ fit) (write.field _ _ fit) (groupAligned a i) (groupAligned b i)
        fromPtr toPtr
    rw [show site + 0 = site from BitVec.add_zero site, ← atPC] at trace
    have inc : word (64 * i) + 64 = word (64 * (i + 1)) := by
      rw [Nat.mul_succ, word, word, BitVec.ofNat_add]
      rfl
    refine ⟨v, trace, ?_, ?_, ?_, ?_, keep.trans stop, reg.trans regs⟩
    · simp only [branch, stop, BitVec.add_assoc, inc,
        Core.Copy.ptr_eq src (n := 256) (i := 64 * (i + 1)) (by decide) (by omega)]
      split <;> rename_i h
      · rw [ite_eq_right (show ¬ i + 1 < 4 by omega)]
      rw [ite_eq_left (show i + 1 < 4 by omega)]
    · rw [heap, mem, show 64 * i = 8 * (8 * i) by omega, copyVerifier_append, Nat.mul_succ]
    · rw [x, BitVec.add_assoc, inc]
    rw [z, BitVec.add_assoc, inc]
  obtain ⟨u, path, after, mem, fromPtr, toPtr, _, reg⟩ :=
    Core.Copy.run (n := 4) (rel := CheckedStep p) P s init step
  have frame : Framed s.mem u.mem dst 288 := by
    rw [mem]
    exact copyVerifier_span _ _ _ _ 36 (by decide) (by decide)
  have fit : 256 + 32 ≤ 288 := by decide
  obtain ⟨v, trace, done, regs, heap⟩ :=
    moveEnd (frame.mapped safe mapped) ex (safe.storeField _ _ fit) (read.field _ _ fit)
      (write.field _ _ fit) (groupAligned a 4) (groupAligned b 4) fromPtr toPtr
  rw [ite_eq_right (by decide)] at after
  rw [← after] at trace
  refine ⟨v, path.trans trace, done, ?_, reg.trans regs⟩
  rw [heap, mem]
  exact copyVerifier_append _ _ _ 32 4

end BtcLean.Impl.ISA.RV64.Execute
