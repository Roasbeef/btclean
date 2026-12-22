import BtcLean.Impl.ISA.X86.EngineWitnessConstructedInputs

/-!
  # The selected legacy verifier at the x86-64 CHECKSIG return link

  Checked claims:
  * The constructor returns through the original link on both branches.
  * The interface tag chooses the zeroed or populated 288-byte result.
    This claim ends before the caller inspects the interface.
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

variable {method : UInt8} {b d : State}

/-- The saved base pointer comes from the original CHECKSIG caller
and the checked RET consumes its actual +2010 link. -/
theorem Constructed.linksWith {start : State}
    (done : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (path : ParserPath v out) (base : BaseCall permissions checkFrame (window 0) start v) :
    d.regs 5 = v.regs 5 ∧
      readLE d.mem (constructorSP + 400) 8 = btcdAMD64OpcodeCheckSigBase + 2010 := by
  obtain ⟨_, _, bp, link, _⟩ := choice.callerWith run path base
  rw [done.stack.2, done.mem, (constructorResult_links _ _ _).2]
  exact ⟨(back.frame _ _ (separate (by decide) (by decide) (by decide))).trans bp,
    (back.frame _ _ (separate (by decide) (by decide) (by decide))).trans link⟩

/-- The clear-flag entry recovers the original base pointer and link. -/
theorem Constructed.links (done : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out) :
    d.regs 5 = v.regs 5 ∧
      readLE d.mem (constructorSP + 400) 8 = btcdAMD64OpcodeCheckSigBase + 2010 := by
  obtain ⟨_, _, base⟩ := entry.context.call.path
  exact done.linksWith back choice run entry.path base

/-- The selected transaction and matching key hash reach the base-verifier
constructor's actual return for every choice of primitive scratch. -/
theorem verifierConstructed (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory body i input sig h
    CheckSigThroughIn m i sig h signature key fun s =>
      ∃ v out t result method,
        KeyParserEntry m body i sig h signature key s v out t result method ∧
        Parsed out result method signature key (fun u => ∃ w,
          ParseReturned out u w method signature key ∧ ∃ y, VerifierSelected out w y ∧
            ∃ b, VerifierRecord out y b ∧ ∃ d, Constructed b d) := by
  apply CheckSigThroughIn.continueWith (verifierRecord bounds selected script unlock size same)
  rintro _ s _ _ _ ⟨v, out, t, result, method, entry, run⟩
  exact ⟨v, out, t, result, method, entry,
    run.continueWith (fun _ ⟨w, done, y, choice, b, back⟩ =>
      ⟨w, done, y, choice, b, back, back.construct choice done entry.encoding.parser⟩)⟩

/-- A matching legacy key hash at the selected block input reaches the
same return with all fields on success and both error words on failure. -/
theorem verifierConstructed_of_weight {b : BtcLean.Block} {tx : Tx}
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : h.length = 20) (same : Hash160.hash160 key.data = h) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val h
    CheckSigThroughIn m i input.scriptSig.code.val h signature key fun s =>
      ∃ v out t result method, KeyParserEntry m tx.body i input.scriptSig.code.val h
        signature key s v out t result method ∧
        Parsed out result method signature key (fun u => ∃ w,
          ParseReturned out u w method signature key ∧ ∃ y, VerifierSelected out w y ∧
            ∃ b, VerifierRecord out y b ∧ ∃ d, Constructed b d) :=
  verifierConstructed (TxLimits.of_weight weight member) selected rfl unlock size same

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
