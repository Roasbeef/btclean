import BtcLean.Impl.ISA.X86.EngineWitnessVerifierSelected
import BtcLean.Impl.ISA.X86.ExecuteVerifierReturn

/-!
  # The caller's argument and return words on x86-64

  Checked claims:
  * Both parse replies leave the outer input slots and links intact.
    The selected script still denotes the exact original 25 bytes.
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

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b : State}


/-- The higher argument words of the enclosing parser still hold
the engine, key and signature from the measured call. -/
theorem VerifierSelected.savedWith (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (path : ParserPath v out) :
    readLE y.mem (parserFrame + 192) 8 = out.regs 0 ∧
    readLE y.mem (parserFrame + 200) 8 = out.regs 3 ∧
    readLE y.mem (parserFrame + 208) 8 = out.regs 1 ∧
    readLE y.mem (parserFrame + 216) 8 = out.regs 7 ∧
    readLE y.mem (parserFrame + 224) 8 = out.regs 6 ∧
    readLE y.mem (parserFrame + 232) 8 = out.regs 8 ∧
    readLE y.mem (parserFrame + 240) 8 = out.regs 9 := by
  obtain ⟨_, _, _, _, _, _, _, mem, _⟩ := run.regs
  have frame := run.start.1.frame
  unfold Framed at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [choice.mem, mem, frame]
  exact path.saved

/-- The original clear-flag parser path preserves the saved arguments. -/
theorem VerifierSelected.saved (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out) :
    readLE y.mem (parserFrame + 192) 8 = out.regs 0 ∧
    readLE y.mem (parserFrame + 200) 8 = out.regs 3 ∧
    readLE y.mem (parserFrame + 208) 8 = out.regs 1 ∧
    readLE y.mem (parserFrame + 216) 8 = out.regs 7 ∧
    readLE y.mem (parserFrame + 224) 8 = out.regs 6 ∧
    readLE y.mem (parserFrame + 232) 8 = out.regs 8 ∧
    readLE y.mem (parserFrame + 240) 8 = out.regs 9 :=
  choice.savedWith run entry.path

/-- The saved registers, links and zero vector survive both parser replies. -/
theorem VerifierSelected.callerWith {start : State}
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (path : ParserPath v out)
    (base : BaseCall permissions checkFrame (window 0) start v) :
    readLE y.mem (parserFrame + 64) 8 = parserFrame + 472 ∧
    readLE y.mem (parserFrame + 72) 8 = btcdAMD64NewBaseSigVerifierBase + 143 ∧
    readLE y.mem (parserFrame + 472) 8 = v.regs 5 ∧
    readLE y.mem (parserFrame + 480) 8 = btcdAMD64OpcodeCheckSigBase + 2010 ∧
    y.regs 46 = 0 ∧ y.regs 47 = 0 ∧ y.regs 14 = 0x6000 ∧ y.fsBase = out.fsBase := by
  obtain ⟨_, bp, link, orig, ret, _⟩ := path.links base.link
  obtain ⟨_, _, _, thread, tls, lo, hi, mem, _⟩ := run.regs
  obtain ⟨_, _, g, fs, low, high⟩ := choice.frame
  obtain ⟨seg, l, h⟩ := run.start.1.abi
  obtain ⟨_, _, vl, vh, _⟩ := path.2.1
  have frame := run.start.1.frame
  unfold Framed at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [choice.mem, mem, frame, bp, link, orig, ret, true_and]
  exact ⟨low.trans (lo.trans (l.trans (vl.trans base.frame.2.2.2.2.1))),
    high.trans (hi.trans (h.trans (vh.trans base.frame.2.2.2.2.2))),
    g.trans (thread.trans run.start.1.regs.2), fs.trans (tls.trans seg)⟩

/-- The original clear-flag parser entry supplies both links and the zero vector. -/
theorem VerifierSelected.caller (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out) :
    readLE y.mem (parserFrame + 64) 8 = parserFrame + 472 ∧
    readLE y.mem (parserFrame + 72) 8 = btcdAMD64NewBaseSigVerifierBase + 143 ∧
    readLE y.mem (parserFrame + 472) 8 = v.regs 5 ∧
    readLE y.mem (parserFrame + 480) 8 = btcdAMD64OpcodeCheckSigBase + 2010 ∧
    y.regs 46 = 0 ∧ y.regs 47 = 0 ∧ y.regs 14 = 0x6000 ∧ y.fsBase = out.fsBase := by
  obtain ⟨_, _, base⟩ := entry.context.call.path
  exact choice.callerWith run entry.path base

/-- On success the script pointer reads all 25 bytes from the selected
locking program, independently of the two parser scratch regions. -/
theorem VerifierSelected.program (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (size : h.length = 20) (ok : w.regs 3 = 0) :
    y.regs 7 = 25 ∧ y.regs 11 = 25 ∧
    ∀ j (hj : j < (Script.payToPubKeyHashScript h).length),
      y.mem (y.regs 2 + word j) = (Script.payToPubKeyHashScript h)[j].toBitVec := by
  have arm := choice.arm
  rw [ite_eq_left ok] at arm
  obtain ⟨_, _, addr, len, cap, _⟩ := arm
  refine ⟨len, cap, fun j hj => ?_⟩
  have bound := keyHashLength size
  have keep := entry.path.kept.trans run.start.1.kept
  obtain ⟨_, _, _, _, _, _, _, mem, _⟩ := run.regs
  rw [addr, choice.mem, mem]
  have span : RV64.Span live 0x9000 25 := RV64.EngineWitness.high (by decide) (by decide)
  exact (keep.byte span (separate (by decide) (by decide) (by decide))
    (show j < 25 by omega)).trans (entry.context.locking j hj)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
