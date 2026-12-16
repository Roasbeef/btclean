import BtcLean.Impl.ISA.X86.EngineWitnessDispatchBytes

/-!
  # Two immutable signature arguments

  Checked claims:
  * The recorded public key and DER-only slice are exactly
    the two byte strings selected by the script parser.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


variable {q r : State} {h : List UInt8}

/-- Both recorded slices come from the same invocation and both
retain the bytes selected by the actual two-push script. -/
theorem DispatchAt.payloads (reached : DispatchAt j a e)
    (invoke : RemovalEntry r x j) (step : LegacyMethod r x)
    (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b) (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (ok : q.regs 7 = 0)
    (arg : LegacyVerifier.At j.mem (r.regs 0) body i h signature.data key.data method)
    (unlock : PushSequence sig [signature, key]) :
    TxRead.slice e.mem (packetPtr + 8) = key.data ∧
    TxRead.slice e.mem (packetPtr + 32) = signature.data.dropLast := by
  obtain ⟨start, _, _, _, _, der, pub, _⟩ :=
    route.receiver copy built back choice run ok
  rw [start.2.1] at der pub
  have prior := invoke.frame step
  have pull : ∀ (addr : Word), (removalSP + 160).toNat ≤ addr.toNat →
      addr.toNat + 8 ≤ patternPtr.toNat → readLE a.mem addr 8 = readLE j.mem addr 8 := by
    intro addr lo hi
    exact (reached.call.frame _ _ (separate (by decide) (hi.trans (by decide))
      (.inl (le_trans (by decide) lo)))).symm.trans (reached.upper _ _ lo hi)
  have held := entry.held unlock reached.upper
  obtain ⟨pk, pl, dk, dl, _⟩ := reached.call.words
  have pubPtr : readLE j.mem (resultSP + 424 + 64) 8 = out.regs 0 :=
    (prior _ _ (separate (by decide) (by decide) (by decide))).trans pub.1
  have pubLen : readLE j.mem (resultSP + 424 + 64 + 8) 8 = out.regs 3 :=
    (prior _ _ (separate (by decide) (by decide) (by decide))).trans pub.2.1
  have pubBytes := arg.key
  rw [start.2.1, TxRead.slice, pubPtr, pubLen] at pubBytes
  have derPtr : readLE j.mem (resultSP + 424 + 40) 8 = out.regs 7 :=
    (prior _ _ (separate (by decide) (by decide) (by decide))).trans der.1
  have derLen : readLE j.mem (resultSP + 424 + 40 + 8) 8 = out.regs 6 + -1 :=
    (prior _ _ (separate (by decide) (by decide) (by decide))).trans der.2.1
  have derBytes := arg.encoding
  rw [start.2.1, TxRead.slice, derPtr, derLen] at derBytes
  constructor
  · rw [TxRead.slice, show packetPtr + 8 + 8 = packetPtr + 16 by decide, pk, pl,
      pull _ (by decide) (by decide), pull _ (by decide) (by decide)]
    change ShaReply.argument e.mem (readLE j.mem (resultSP + 424 + 64) 8)
      (readLE j.mem (resultSP + 424 + 64 + 8) 8) = _
    rw [pubPtr, pubLen, held.1, pubBytes]
  · rw [TxRead.slice, show packetPtr + 32 + 8 = packetPtr + 40 by decide, dk, dl,
      pull _ (by decide) (by decide), pull _ (by decide) (by decide)]
    change ShaReply.argument e.mem (readLE j.mem (resultSP + 424 + 40) 8)
      (readLE j.mem (resultSP + 424 + 40 + 8) 8) = _
    rw [derPtr, derLen, held.2, derBytes]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
