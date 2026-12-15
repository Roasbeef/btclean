import BtcLean.Impl.ISA.RV64.EngineWitnessPatternRequest

/-!
  # The allocator called from the selected base verifier

  Checked claims:
  * The two linked calls preserve all original signature bytes,
    the full program and the checked encoder image.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}

/-- The actual selected input yields a call to the byte allocator
through the removal and encoding routines. -/
theorem RemovalCall.allocate
    (reached : RemovalCall (verifierMemory body i input sig h) h signature t x j)
    (step : LegacyMethod r x)
    (route : Routed z r) (copy : Copied signature d z)
    (built : Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t v w method signature key)
    (entry : ParserEntry (verifierMemory body i input sig h) body i sig h signature key a s t)
    (bounds : TxLimits body) (selected : body.inputs.val[i]? = some input)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    ∃ k l, PatternCall j k ∧ PatternRequest signature.data k l := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ok := (verifierInstalled valid fit unlock size input).1
  have support := (DigestLayout.setupIn ok).2
  have byte := DigestLayout.reloadIn (a := btcdRV64ByteTypeBase) (code := btcdRV64ByteType)
    ok 46 rfl (descriptor 38 rfl (by decide +kernel))
  have prior := ((entry.kept.trans (built.kept back choice run)).trans copy.kept).trans
    (route.kept.trans (step.kept.trans reached.kept))
  obtain ⟨k, start⟩ := reached.pattern
  obtain ⟨l, ask⟩ := start.request reached (support.after prior) (byte.after prior)
  exact ⟨k, l, start, ask⟩

/-- The two nested frames hold the original signature and program
headers, both links and the exact size reserved by pushEncoding. -/
theorem PatternRequest.saved (ask : PatternRequest signature.data k l)
    (start : PatternCall j k) (call : RemovalCall m h signature t x j) :
    readLE l.mem patternSP 8 = btcdRV64RemoveSignatureBase + 68 ∧
    readLE l.mem (patternSP + 56) 8 = word (Script.pushEncoding signature.data).length ∧
    readLE l.mem (patternSP + 96) 8 = j.regs 13 ∧
    readLE l.mem (patternSP + 104) 8 = word signature.data.length ∧
    readLE l.mem patternEntrySP 8 = btcdRV64BaseSigVerifierVerifyBase + 54 ∧
    SliceAt l.mem (patternEntrySP + 64) 0x9000 25 25 ∧
    ParserSlice m l.mem (j.regs 13) (j.regs 14) signature.data := by
  have frame : Framed k.mem l.mem patternSP 112 := by rw [ask.mem]; exact patternMemory_frame
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, call.input.1, call.input.2.1,
    (fun n hn => ((start.kept.trans ask.kept).byte call.input.2.1.backing
      call.input.2.1.outside hn).trans (call.input.2.2.1 n hn)), call.input.2.2.2⟩
  · rw [ask.mem, patternMemory, patternSaved, show patternSP + 0 = patternSP by decide,
      DisjointRead.read_store,
      DisjointRead.read_store, DisjointRead.read_store, Scan.read_eight, start.link] <;>
      exact separate (by decide) (by decide) (by decide)
  · rw [ask.mem, patternMemory, Scan.read_eight]
  · rw [ask.mem, patternMemory, DisjointRead.read_store, patternSaved, Scan.read_eight,
      start.args.1]
    exact separate (by decide) (by decide) (by decide)
  · rw [ask.mem, patternMemory, DisjointRead.read_store, patternSaved, DisjointRead.read_store,
      Scan.read_eight, start.args.2.1, call.input.1] <;>
      exact separate (by decide) (by decide) (by decide)
  · rw [ask.mem, patternMemory, patternSaved, DisjointRead.read_store, DisjointRead.read_store,
      DisjointRead.read_store, DisjointRead.read_store, start.outer] <;>
      exact separate (by decide) (by decide) (by decide)
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans start.script.1
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans start.script.2.1
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans start.script.2.2

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
