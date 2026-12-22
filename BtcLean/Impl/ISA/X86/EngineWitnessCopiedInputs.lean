import BtcLean.Impl.ISA.X86.EngineWitnessCopiedFields

/-!
  # The preserved x86-64 CHECKSIG inputs and outer frame

  Checked claims:
  * Both verifier copies preserve the original argument bytes.
  * The dispatcher link, saved frame, signature length and engine
    lie outside both write regions.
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

variable {method : UInt8} {b d q : State}

/-- The two copied objects fit within the same private frame. -/
theorem Copied.frame (copy : Copied signature d q) :
    Framed d.mem q.mem (resultSP + 424) 592 := by
  rw [copy.mem]
  exact verifierMoves_framed _ _

/-- All bytes outside the caller's private frame remain protected. -/
theorem Copied.kept (copy : Copied signature d q) :
    Core.Heap.Preserved live old 296 d.mem q.mem :=
  fun _ _ span gap => copy.frame _ _ (outside (by decide) (by decide) span gap)

/-- The engine keeps the receiver and selected locking script. -/
theorem Copied.fixed (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out) :
    FromConstructor m i sig h q.mem :=
  (built.fixed back choice run entry).after (fun _ _ read => copy.frame _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))

/-- Both the public key and the full signature bytes agree with
the original parser arguments on either return. -/
theorem Copied.slices (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (unlock : PushSequence sig [signature, key]) :
    ParserSlice q.mem (out.regs 0) (out.regs 3) key.data ∧
    ParserSlice q.mem (out.regs 7) (out.regs 6) signature.data := by
  have frame := copy.frame
  obtain ⟨kg, sg⟩ := entry.separatedAt (atAddr := resultSP + 424)
    (count := 592)
    unlock (separate (by decide) (by decide) (by decide))
  obtain ⟨pk, sb⟩ := built.slices back choice run entry unlock
  exact ⟨⟨pk.1, pk.2.1, fun j hj => (frame.byte kg hj).trans (pk.2.2.1 j hj), pk.2.2.2⟩,
    sb.1, sb.2.1, fun j hj => (frame.byte sg hj).trans (sb.2.2.1 j hj), sb.2.2.2⟩

/-- The saved dispatch link, base pointer, engine and signature length
are unchanged on both arms. -/
theorem Copied.linksWith (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (verifier : ∃ t, CheckSigPopped m sig signature key s t ∧
      BaseCall permissions checkFrame (window 0) t v)
    (parser : ParserPath v out)
    (call : CheckSigCall m sig h signature key z s) :
    readLE q.mem (resultSP + 1096) 8 = window 0 ∧
    readLE q.mem (resultSP + 352) 8 = word signature.data.length ∧
    readLE q.mem (resultSP + 1048) 8 = s.regs 5 ∧
    readLE q.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543 := by
  have same := copy.frame
  unfold Framed at same
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [same]
  exact built.savedCallerWith back choice run verifier parser call

/-- The clear-flag call retains the same saved caller frame. -/
theorem Copied.links (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (call : CheckSigCall m sig h signature key z s) :
    readLE q.mem (resultSP + 1096) 8 = window 0 ∧
    readLE q.mem (resultSP + 352) 8 = word signature.data.length ∧
    readLE q.mem (resultSP + 1048) 8 = s.regs 5 ∧
    readLE q.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543 :=
  copy.linksWith built back choice run entry.context.call.path entry.path call

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
