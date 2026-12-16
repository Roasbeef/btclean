import BtcLean.Impl.ISA.Spend.LegacySignedDispatchX86
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchRead

/-!
  # The signed x86-64 checker reaches the ECDSA primitive

  Checked claims:
  * For the selected signed example every permitted scratch choice
    reaches the ECDSA call with three readable immutable slices.
  * The independent ECDSA value from the actual call equals the Script
    verdict. This does not assert a return from the checker.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Script KeyHashFixture X86.EngineWitness.KeyHash

set_option maxRecDepth 32768


/-- The three actual arguments of the x86-64 ECDSA entry supply the
entire input to the mathematical operation. -/
def ecdsaValue (f : X86.State) : Bool :=
  ScriptCrypto.verify f.mem (f.regs 0) (f.regs 3) (f.regs 7) (f.regs 6)
    (f.regs 9) (f.regs 10)

/-- The earlier checked record and the actual ECDSA entry select
the same bytes in the same order. -/
theorem signedSingle_crypto_value {d f : X86.State} (record : SignedRecord d)
    (inputs : CryptoReadback d f) :
    ecdsaValue f = scriptCheck .none signedCoins 2 signedSingle.tx ∧ ecdsaValue f = true := by
  have actual : ecdsaValue f = scriptCheck .none signedCoins 2 signedSingle.tx :=
    (ScriptCrypto.verify_reads (inputs.1.trans record.1) (inputs.2.1.trans record.2.1)
      (inputs.2.2.trans record.2.2.1)).trans signedSingle_ecdsa
  exact ⟨actual, actual.trans signedSingle_accepts⟩

/-- Continue the very same checked path after the call. The
checker and selector states are retained for their return paths. -/
def SignedCryptoThrough (next : X86.State → X86.State → X86.State → X86.State →
    X86.State → Prop) : Prop :=
  XDispatchThrough signedSingle.tx 2 signedSingle.input signedSingle.hash
    signedSingle.signature signedSingle.key 0x83 true fun j y d =>
      SignedRecord d ∧ ∃ e f, SelectorAt d e ∧ CryptoAt d e f ∧
        CryptoAccess f ∧ CryptoReadback d f ∧
        ecdsaValue f = scriptCheck .none signedCoins 2 signedSingle.tx ∧ ecdsaValue f = true ∧
        next j y d e f

/-- The signed example reaches the linked ECDSA method with a true
mathematical verification value on the three measured operands. -/
theorem signedSingle_crypto : SignedCryptoThrough (fun _ _ _ _ _ => True) := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ := signedSingle_x86
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro _ a _ _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call,
    arg, step, now, invoke, reads, deletion, view, code, digest, result,
    l, k, start, request, saved, images, earlier⟩
  refine ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call,
    arg, step, now, invoke, reads, deletion, view, code, digest, result,
    l, k, start, request, saved, images, ?_⟩
  intro scratch
  obtain ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, pattern,
    find, inputs, ask, later⟩ := earlier scratch
  refine ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, pattern,
    find, inputs, ask, ?_⟩
  intro second
  obtain ⟨alloc, scan, answer, path, mem, data, ret, removal, actual, hash, raw, hashAt,
    matching, arm, q, cut, req, reply⟩ := later second
  refine ⟨alloc, scan, answer, path, mem, data, ret, removal, actual, hash, raw, hashAt,
    matching, arm, q, cut, req, ?_⟩
  intro third
  obtain ⟨g, result, issued, returned, value, state, reached, record⟩ := reply third
  obtain ⟨e, early⟩ := reached.route
  obtain ⟨f, crypto⟩ := early.invoke reached
  obtain ⟨access, arguments⟩ := reached.operands early crypto returned invoke step route copy
    built back choice done entry.encoding.parser ok signedSingle.seq
  obtain ⟨agrees, accepted⟩ := signedSingle_crypto_value record arguments
  exact ⟨g, result, issued, returned, value, state, reached, record, e, f,
    early, crypto, access, arguments, agrees, accepted, trivial⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
