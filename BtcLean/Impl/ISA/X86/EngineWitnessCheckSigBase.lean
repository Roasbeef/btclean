import BtcLean.Impl.ISA.X86.EngineWitnessCheckSigLegacy

/-!
  # The x86-64 legacy signature verifier call

  Checked claims:
  * With nil witness state the legacy branch checks only bit 20.
  * The second nipN return supplies the signature, nil error and caller frame.
  * The actual engine configuration selects the legacy verifier path.
  * From that return to the constructor the only writes are in the handler frame.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

/-- The two clearing loops, signature spill and actual CALL
link leave every byte outside the handler's reserved range intact. -/
theorem baseFrame (run : BaseCall permissions checkFrame (window 0) t v) :
    Framed t.mem v.mem checkFrame 1400 := by
  obtain ⟨heap, zero, saved⟩ := run.memory
  intro a n away
  erw [saved, (away.storeField 288 8 (by decide)).read_store,
    zero a n (away.storeField 720 592 (by decide))]
  exact saveSignature_framed _ _ _ _ _ a n (away.storeField 648 64 (by decide))

/-- Both successful pops, a nonempty signature and the selected
engine reach the linked legacy constructor without assuming its result. -/
theorem CheckSigPopped.enterWith {bits : Word}
    (popped : CheckSigPopped m sig signature key s t)
    (code : CheckSigCode s.mem)
    (unlock : PushSequence sig [signature, key])
    (program : readLE t.mem (window 0 + 392) 8 = 0)
    (flags : readLE t.mem (window 0 + 0) 4 = bits)
    (clear : ((bits.truncate 32).zeroExtend 64).getLsbD 20 = false)
    (taproot : readLE t.mem (window 0 + 424) 8 = 0) :
    ∃ v, BaseCall permissions checkFrame (window 0) t v := by
  obtain ⟨_, _, _, _, _, _, _, lo, hi, _, _, top, _, _, _, low, high, _, _, _, _, ok, _⟩ :=
    popped.path
  have nonempty : t.regs 3 ≠ 0 := by
    obtain ⟨positive, bound⟩ := unlock.bounds signature (by simp)
    rw [popped.signatureWords.2.1]
    intro eq
    have nz := congrArg BitVec.toNat eq
    simp [word] at nz
    omega
  have image := Eval.preserve popped.path.trace code.handler.1 code.handler.2.1
  exact enterBaseWith image code.handler.2.1 (writable (by decide) (by decide))
    (readable (by decide)) popped.pc top ok popped.empty.1 nonempty (low.trans lo)
    (high.trans hi) (readable (by decide)) (separate (by decide) (by decide) (by decide))
    program flags clear taproot

/-- The clear-flags caller preserves the selected constructor through the call. -/
theorem CheckSigPopped.base (popped : CheckSigPopped m sig signature key s t)
    (code : CheckSigCode s.mem) (held : FromConstructor m i sig h s.mem)
    (unlock : PushSequence sig [signature, key]) :
    ∃ v, BaseCall permissions checkFrame (window 0) t v ∧ FromConstructor m i sig h v.mem := by
  have fields := held.taken popped.path
  obtain ⟨program, flags, taproot⟩ := fields.legacy
  obtain ⟨v, run⟩ := popped.enterWith code unlock program flags rfl taproot
  refine ⟨v, run, fields.after ?_⟩
  intro a n read
  exact baseFrame run _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
