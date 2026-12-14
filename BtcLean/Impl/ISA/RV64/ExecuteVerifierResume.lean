import BtcLean.Impl.ISA.RV64.ExecuteVerifierLoop

/-!
  # The two linked RV64 copies after newBaseSigVerifier

  Checked claims:
  * The setup instructions name the returned object and both destinations.
  * Both loops and the branch use the reached pointers and error registers.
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

/-- The first copy moves the constructor result to the 736-byte
offset. The second copy moves that object to the 432-byte offset. -/
theorem pointMove (last : Bool)
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (top : r 2 = sp) :
    CheckedArrives p
      ⟨btcdRV64OpcodeCheckSigBase + (if last then 1846 else 1728), r, m⟩ (fun t =>
        t.pc = btcdRV64OpcodeCheckSigBase + (if last then 1856 else 1738) ∧
        t.mem = m ∧ SignatureRegs r t.regs ∧
        t.regs 8 = sp + word (if last then 736 else 8) ∧
        t.regs 7 = sp + word (if last then 432 else 736) ∧
        t.regs 6 = sp + word (if last then 736 else 8) + word 256) := by
  cases last <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rv_block mapped 1738
    rw [top]
    exact ⟨_, .refl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  rv_block mapped 1856
  rw [top]
  exact ⟨_, .refl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

private theorem slotsAligned (aligned : sp.toNat % 8 = 0) (n : Nat)
    (off : n % 8 = 0) : (sp + word n).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
  omega

/-- The caller executes either full 288-byte copy from its measured
setup instructions through the last store. -/
theorem moveVerifier (last : Bool)
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig s.mem)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (safe : DisjointRead sp 1104 btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (read : Span p.readable sp 1104) (write : Span p.writable sp 1104)
    (aligned : sp.toNat % 8 = 0)
    (pc : s.pc = btcdRV64OpcodeCheckSigBase + (if last then 1846 else 1728))
    (top : s.regs 2 = sp) :
    CheckedArrives p s (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + (if last then 1964 else 1846) ∧
      t.mem = copyVerifier s.mem (sp + word (if last then 736 else 8))
        (sp + word (if last then 432 else 736)) 36 ∧ SignatureRegs s.regs t.regs) := by
  obtain ⟨u, path, entry, heap, regs, src, dst, stop⟩ := pointMove last mapped ex top
  rw [← pc] at path
  rw [← heap] at mapped
  let i := if last then 736 else 8
  let j := if last then 432 else 736
  let site := btcdRV64OpcodeCheckSigBase + (if last then 1856 else 1738)
  have chosen : site = btcdRV64OpcodeCheckSigBase + 1738 ∨
      site = btcdRV64OpcodeCheckSigBase + 1856 := by cases last <;> decide
  have dstFit : j + 288 ≤ 1104 := by cases last <;> decide
  obtain ⟨img, access, gap⟩ := moveSite mapped ex chosen (safe.storeField j _ dstFit)
  obtain ⟨v, trace, done, mem, saved⟩ := moveLoop img access gap
    (read.field i 288 (by cases last <;> decide)) (write.field j _ dstFit)
    (slotsAligned aligned _ (by cases last <;> decide))
    (slotsAligned aligned _ (by cases last <;> decide)) entry src dst stop
  refine ⟨v, path.trans trace, ?_, ?_, regs.trans saved⟩
  · rw [done]
    cases last <;> rfl
  rw [mem, heap]

/-- The actual interface tag controls the branch after the two copies.
Both outgoing states retain the receiver, length and full error pair. -/
theorem inspectInterface (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (read : Span p.readable sp 1104) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 1964, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + (if r 10 = 0 then 2032 else 1978) ∧
      t.mem = m ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 16 = readLE m (sp + 1096) 8 ∧ t.regs 11 = readLE m (sp + 360) 8 ∧
      t.regs 13 = r 10 ∧ t.regs 14 = r 11) := by
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, ?_, rfl, top, rfl, rfl, rfl, rfl, rfl⟩
  simp only [beq_iff_eq]
  split <;> rfl

end BtcLean.Impl.ISA.RV64.Execute
