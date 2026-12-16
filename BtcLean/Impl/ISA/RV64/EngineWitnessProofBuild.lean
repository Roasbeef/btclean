import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierDigest
import BtcLean.Impl.ISA.RV64.EngineWitnessProofWords

/-!
  # The RV64 signing method builds its verification request

  Checked claims:
  * The returned digest and saved verifier produce the exact 104-byte record.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}



/-- The measured digest return resumes the base method, which clears its
local record and loads all four headers from the caller's actual values. -/
theorem VerifierDigest.prepare {msgBytes : List UInt8} (result : VerifierDigest u c msgBytes)
    (code : Loaded live old c.mem btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify
      (TextAccess permissions btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size))
    (saved : readLE c.mem (removalSP + 168) 8 = proofReceiver) :
    ∃ d, CheckedTrace permissions c d ∧ d.pc = btcdRV64BaseSigVerifierVerifyBase + 196 ∧
      d.regs 2 = removalSP ∧ d.regs 27 = 0x6000 ∧ d.regs 5 = proofRecord ∧
      d.regs 6 = proofReceiver ∧ d.mem = proofPrepared c.mem c.regs := by
  have ex := code.2.1
  have safe : DisjointRead removalSP 160 btcdRV64BaseSigVerifierVerifyBase
      btcdRV64BaseSigVerifierVerify.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  have write : Span permissions.writable removalSP 160 := writable (by decide) (by decide)
  have read : Span permissions.readable proofReceiver 112 := readable (by decide)
  obtain ⟨i, clear, pc, top, g, recAddr, p, n, k, blank⟩ :=
    proofClear code.1 ex safe write (by decide) result.caller.1
  rw [← result.pc] at clear
  have first : CheckedTrace permissions c i := clear
  have addr : readLE i.mem (removalSP + 168) 8 = proofReceiver := by
    rw [blank, proofBlank_frame _ _ (separate (by decide) (by decide) (by decide)), saved]
  obtain ⟨j, pub, loc, sp, gor, base, ptr, h, l, cap, firstMem⟩ :=
    proofKey (first.mapped code.1 ex.2) ex safe write (by decide) top
      ⟨by decide, readable (by decide)⟩ addr read (by decide)
  rw [← pc] at pub
  have second : CheckedTrace permissions c j := first.trans pub
  obtain ⟨y, der, phase, stack, g1, base1, ptr1, h1, l1, cap1, secondMem⟩ :=
    proofDer (second.mapped code.1 ex.2) ex safe write (by decide) sp false ptr read (by decide)
  change CheckedTrace permissions ⟨btcdRV64BaseSigVerifierVerifyBase + 154, j.regs, j.mem⟩ y at der
  rw [← loc] at der
  have third : CheckedTrace permissions c y := second.trans der
  have next : y.pc = btcdRV64BaseSigVerifierVerifyBase + 172 := phase
  obtain ⟨z, again, last, top', g2, base2, ptr2, h2, l2, cap2, thirdMem⟩ :=
    proofDer (third.mapped code.1 ex.2) ex safe write (by decide) stack true ptr1 read (by decide)
  change CheckedTrace permissions ⟨btcdRV64BaseSigVerifierVerifyBase + 172, y.regs, y.mem⟩ z
    at again
  rw [← next] at again
  have fourth : CheckedTrace permissions c z := third.trans again
  have atHash : z.pc = btcdRV64BaseSigVerifierVerifyBase + 190 := last
  obtain ⟨d, done, final, top'', g3, base3, ptr3, _, _, _, finalMem⟩ :=
    proofDigest (fourth.mapped code.1 ex.2) ex safe write (by decide) top'
  rw [← atHash] at done
  refine ⟨d, fourth.trans done, final, top'', ?_, ?_, ptr3.trans ptr2, ?_⟩
  · rw [g3, g2, g1, gor, g, result.caller.2]
  · rw [base3, base2, base1, base, recAddr]
    rfl
  rw [finalMem, thirdMem, secondMem, firstMem, blank]
  unfold proofPrepared proofHash
  rw [h2, l2, cap2, h1, l1, cap1, h, l, cap, p, n, k]
  rfl

/-- On missing-output SINGLE, the measured digest return resumes the base method, which clears its
local record and loads all four headers from the caller's actual values. -/
theorem SingleReturned.prepare (result : SingleReturned u b c)
    (code : Loaded live old c.mem btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify
      (TextAccess permissions btcdRV64BaseSigVerifierVerifyBase btcdRV64BaseSigVerifierVerify.size))
    (saved : readLE c.mem (removalSP + 168) 8 = proofReceiver) :
    ∃ d, CheckedTrace permissions c d ∧ d.pc = btcdRV64BaseSigVerifierVerifyBase + 196 ∧
      d.regs 2 = removalSP ∧ d.regs 27 = 0x6000 ∧ d.regs 5 = proofRecord ∧
      d.regs 6 = proofReceiver ∧ d.mem = proofPrepared c.mem c.regs :=
  result.verifier.prepare code saved

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
