import BtcLean.Impl.ISA.Spend.SignatureSpace
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierReturned
import BtcLean.Impl.ISA.X86.ExecuteVerifierFields

/-!
  # The original x86-64 verifier header after the two parser services

  Checked claims:
  * The receiver, active script, zero separator, saved arguments
    and signature capacity follow from the same parser return.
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


/-- The measured signature capacity accommodates the entire prefix
after removing the final method byte. -/
theorem ParserEntry.prefixFits (entry : ParserEntry m body i sig h signature key s v out)
    (unlock : PushSequence sig [signature, key]) :
    (out.regs 6 + -1).toNat ≤ (out.regs 8).toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, capacity⟩ := entry.path.2.1
  obtain ⟨_, _, _, _, _, cap⟩ := entry.context.call.words
  rw [entry.sigBytes.prefix, capacity, cap]
  exact unlock.signaturePrefix

variable {method : UInt8}

/-- The receiver and the signature length and capacity remain in
the enclosing frame after the parser's actual return. -/
theorem ParseReturned.callerWith (run : ParseReturned out u w method signature key)
    (path : ParserPath v out) (engine : out.regs 9 = window 0) :
    readLE w.mem (parserFrame + 224) 8 = out.regs 6 ∧
    readLE w.mem (parserFrame + 232) 8 = out.regs 8 ∧
    readLE w.mem (parserFrame + 240) 8 = window 0 := by
  obtain ⟨_, _, _, _, _, _, _, mem, _⟩ := run.regs
  obtain ⟨_, _, _, _, len, cap, vm⟩ := path.saved
  have frame := run.start.1.frame
  rw [mem]
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [frame _ _ (separate (by decide) (by decide) (by decide))]
  · exact len
  · exact cap
  exact vm.trans engine

/-- The outer argument slots stay above both parser frames. The selected
locking script is still the original 25-byte slice starting at 0x9000. -/
theorem ParseReturned.header (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (size : h.length = 20) :
    readLE w.mem (parserFrame + 224) 8 = out.regs 6 ∧
    readLE w.mem (parserFrame + 232) 8 = out.regs 8 ∧
    readLE w.mem (parserFrame + 240) 8 = window 0 ∧
    SliceAt w.mem (window 0 + 128) (window 1) 2 2 ∧
    readLE w.mem (window 0 + 152) 8 = 1 ∧
    SliceAt w.mem (window 1 + 24) 0x9000 25 25 ∧ readLE w.mem (window 0 + 168) 8 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, mem, _⟩ := run.regs
  have frame := run.start.1.frame
  have fixed := entry.fixed.after (fun _ _ read => frame _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))
  obtain ⟨header, _, pk, zero⟩ := fixed.scripts size
  obtain ⟨len, cap, vm⟩ := run.callerWith entry.path entry.engine
  have active := entry.current
  rw [entry.engine] at active
  refine ⟨len, cap, vm, ?_, ?_, ?_, ?_⟩
  all_goals rw [mem]
  · exact header
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans active
  · exact pk
  exact zero

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
