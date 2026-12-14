import BtcLean.Impl.ISA.X86.EngineWitnessVerifierExit

/-!
  # Live inputs after the enclosing x86-64 parser returns

  Checked claims:
  * The two parser replies, both callees and the record writes change
    only the reserved frame, retaining both selected byte strings.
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


/-- The parser's only output writes lie in its caller's 112-byte record. -/
theorem VerifierRecord.frame (back : VerifierRecord out y b) :
    Framed y.mem b.mem (parserFrame + 80) 112 := by
  rw [back.mem]
  apply recordFramed

/-- The links, input slices, and receiver stay outside both parser
scratch regions and the fresh record. -/
theorem VerifierRecord.through (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key) :
    Framed out.mem b.mem 0x7000 (parseExtent + 128) := by
  obtain ⟨_, _, _, _, _, _, _, mem, _⟩ := run.regs
  intro x n gap
  have apart : DisjointRead (parserFrame + 80) 112 x n :=
    gap.storeField (parseExtent + 16) 112 (by decide)
  rw [back.frame _ _ apart, choice.mem, mem]
  exact run.start.1.frame _ _ (fun j hj => Nat.le_trans (Nat.le_add_right _ 128) (gap j hj))

/-- The complete parser run retains all bytes protected by the caller. -/
theorem VerifierRecord.kept (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key) :
    Core.Heap.Preserved live old 296 out.mem b.mem :=
  fun _ _ span gap => back.through choice run _ _ (outside (by decide) (by decide) span gap)

/-- The checked writes miss the engine and the active locking slice. -/
theorem VerifierRecord.fixed (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out) :
    FromConstructor m i sig h b.mem :=
  entry.fixed.after (fun _ _ read => back.through choice run _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))

/-- Both the public key and the full signature bytes agree with
the original parser arguments on either return. -/
theorem VerifierRecord.slices (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (unlock : PushSequence sig [signature, key]) :
    ParserSlice b.mem (out.regs 0) (out.regs 3) key.data ∧
    ParserSlice b.mem (out.regs 7) (out.regs 6) signature.data := by
  have frame := back.through choice run
  obtain ⟨kg, sg⟩ := entry.separatedAt (atAddr := 0x7000) (count := parseExtent + 128)
    unlock (separate (by decide) (by decide) (by decide))
  have pk := entry.keyBytes
  have sb := entry.sigBytes
  exact ⟨⟨pk.1, pk.2.1, fun j hj => (frame.byte kg hj).trans (pk.2.2.1 j hj), pk.2.2.2⟩,
    sb.1, sb.2.1, fun j hj => (frame.byte sg hj).trans (sb.2.2.1 j hj), sb.2.2.2⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
