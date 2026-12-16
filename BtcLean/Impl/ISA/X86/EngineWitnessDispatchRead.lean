import BtcLean.Impl.ISA.X86.EngineWitnessDispatchAccess

/-!
  # The live operands at the ECDSA boundary

  Checked claims:
  * The two checked calls keep the immutable input bytes and
    supply all three readable slices.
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

private theorem same {ptr len : Word}
    (frame : Framed m heap ecdsaSP 120)
    (gap : DisjointRead ecdsaSP 120 ptr len.toNat) :
    ShaReply.argument heap ptr len = ShaReply.argument m ptr len := by
  unfold ShaReply.argument
  apply congrArg List.ofFn
  funext j
  rw [frame.byte gap j.isLt]

/-- With the returned 32-byte allocation, all three register
slices are readable and retain their corresponding caller inputs. -/
theorem DispatchAt.operandsFor (reached : DispatchAt j a e)
    (route2 : SelectorAt e g) (crypto : CryptoAt e g f)
    (slice : a.regs 0 = singlePtr ∧ a.regs 3 = 32 ∧ a.regs 1 = 32)
    (invoke : RemovalEntry r x j) (step : LegacyMethod r x)
    (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b) (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (ok : q.regs 7 = 0)
    (unlock : PushSequence sig [signature, key]) :
    CryptoAccess f ∧ CryptoReadback e f := by
  obtain ⟨kp, kl, kc, dp, dl, dc, hp, hl, hc⟩ :=
    reached.inputs crypto invoke step route copy built back choice run ok
  obtain ⟨kg, dg⟩ := entry.separatedAt (atAddr := ecdsaSP) (count := 120) unlock
    (separate (by decide) (by decide) (by decide))
  have sizeK : (out.regs 3).toNat = key.data.length := by
    have bound := entry.keyBytes.2.2.2.2
    rw [entry.keyBytes.1, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have sizeD : (out.regs 6 + -1).toNat = signature.data.length - 1 := by
    have bound := entry.sigBytes.2.2.2.2
    rw [entry.sigBytes.prefix, word, BitVec.toNat_ofNat, List.length_dropLast,
      Nat.mod_eq_of_lt (by omega)]
  constructor
  · unfold CryptoAccess
    rw [kp, kl, kc, dp, dl, dc, hp, hl, hc, slice.1, slice.2.1,
      slice.2.2]
    refine ⟨entry.keyFits unlock, entry.prefixFits unlock, rfl, rfl, ?_, ?_, readable (by decide)⟩
    · rw [sizeK]
      exact entry.keyBytes.2.1
    rw [sizeD]
    simpa using entry.sigBytes.2.1.field 0 (signature.data.length - 1) (by omega)
  have frame := crypto.frame route2
  obtain ⟨a0, a3, _, a7, a6, _, a9, a10, _⟩ := crypto.args
  unfold CryptoReadback TxRead.slice
  rw [reached.call.packet, show packetPtr + 8 + 8 = packetPtr + 16 by decide,
    show packetPtr + 32 + 8 = packetPtr + 40 by decide,
    show packetPtr + 80 + 8 = packetPtr + 88 by decide,
    ← a0, ← a3, ← a7, ← a6, ← a9, ← a10]
  refine ⟨same frame ?_, same frame ?_, same frame ?_⟩
  · rw [kp, kl, sizeK]
    exact kg
  · rw [dp, dl, sizeD]
    simpa using dg.field 0 (signature.data.length - 1) (by omega)
  rw [hp, hl, slice.1, slice.2.1]
  exact separate (by decide) (by decide) (by decide)

/-- The actual key load and DER prefix load stay within the original
script while the hash load stays within the returned digest. -/
theorem DispatchAt.operands (reached : DispatchAt j a e)
    (route2 : SelectorAt e g) (crypto : CryptoAt e g f) (returned : SingleReturned k a)
    (invoke : RemovalEntry r x j) (step : LegacyMethod r x)
    (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b) (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (ok : q.regs 7 = 0)
    (unlock : PushSequence sig [signature, key]) :
    CryptoAccess f ∧ CryptoReadback e f :=
  reached.operandsFor route2 crypto returned.slice invoke step route copy built back choice
    run entry ok unlock

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
