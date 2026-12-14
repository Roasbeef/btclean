import BtcLean.Impl.ISA.X86.EngineWitnessConstructedReturn

/-!
  # Memory through the selected x86-64 verifier constructor

  Checked claims:
  * The local records and caller output stay inside the measured frame.
  * Both original slices and all fixed engine fields survive the writes.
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

/-- Only the two adjacent local records and the result are written. -/
theorem Constructed.frame (done : Constructed b d) :
    Framed b.mem d.mem (constructorSP + 168) 528 := by
  rw [done.mem]
  intro x n gap
  have apart : DisjointRead (constructorSP + 408) 288 x n :=
    gap.storeField 240 288 (by decide)
  exact (constructorResult_framed _ _ _ _ _ apart).trans
    (localCopies_framed _ _ _ _ (fun j hj => le_trans (by decide) (gap j hj)))

/-- The primitive scratch, parser and constructor writes together
stay within their caller's stack frame. -/
theorem Constructed.through (done : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key) :
    Framed out.mem d.mem 0x7000 (parseExtent + 712) := by
  intro x n gap
  have apart : DisjointRead (constructorSP + 168) 528 x n :=
    gap.storeField (parseExtent + 184) 528 (by decide)
  exact (done.frame _ _ apart).trans (back.through choice run _ _
    (fun j hj => le_trans (by decide) (gap j hj)))

/-- The complete constructor run retains all bytes protected by the caller. -/
theorem Constructed.kept (done : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key) :
    Core.Heap.Preserved live old 296 out.mem d.mem :=
  fun _ _ span gap => done.through back choice run _ _ (outside (by decide) (by decide) span gap)

/-- The checked writes miss the engine and the active locking slice. -/
theorem Constructed.fixed (done : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out) :
    FromConstructor m i sig h d.mem :=
  entry.fixed.after (fun _ _ read => done.through back choice run _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))))

/-- Both the public key and the full signature bytes agree with
the original parser arguments on either return. -/
theorem Constructed.slices (done : Constructed b d) (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (unlock : PushSequence sig [signature, key]) :
    ParserSlice d.mem (out.regs 0) (out.regs 3) key.data ∧
    ParserSlice d.mem (out.regs 7) (out.regs 6) signature.data := by
  have frame := done.through back choice run
  obtain ⟨kg, sg⟩ := entry.separatedAt (atAddr := 0x7000) (count := parseExtent + 712)
    unlock (separate (by decide) (by decide) (by decide))
  have pk := entry.keyBytes
  have sb := entry.sigBytes
  exact ⟨⟨pk.1, pk.2.1, fun j hj => (frame.byte kg hj).trans (pk.2.2.1 j hj), pk.2.2.2⟩,
    sb.1, sb.2.1, fun j hj => (frame.byte sg hj).trans (sb.2.2.1 j hj), sb.2.2.2⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
