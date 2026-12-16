import BtcLean.Impl.ISA.Spend.LegacySignedCryptoX86
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchBack

/-!
  # The signed x86-64 btcd input returns true to CHECKSIG

  Checked claims:
  * The actual ECDSA request admits a response under every
    independent choice of private scratch memory.
  * Four linked returns deliver that result to the original
    CHECKSIG caller. The result has not yet been pushed.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Script KeyHashFixture X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

/-- The two parsed operand sizes in the selected signed example
and the already measured call discharge the service guard. -/
theorem signedSingle_request {j y d e f : X86.State} (reached : DispatchAt j y d)
    (record : SignedRecord d) (route : SelectorAt d e) (crypto : CryptoAt d e f)
    (access : CryptoAccess f) (bytes : CryptoReadback d f) : CryptoRequest f := by
  have key := congrArg List.length (bytes.1.trans record.1)
  have der := congrArg List.length (bytes.2.1.trans record.2.1)
  simp only [ShaReply.argument, List.length_ofFn] at key der
  exact crypto.request route reached access (key.trans (by decide +kernel))
    (der.trans (by decide +kernel))

/-- The earlier allocations and this primitive have separate scratch
choices. Each one reaches a checked caller with AX equal to one. -/
def SignedVerdictThrough (next : X86.State → X86.State → Prop) : Prop :=
  SignedCryptoThrough fun j _ _ _ f => CryptoRequest f ∧ ∀ scratch, ∃ r x s t,
    RemovalEntry r x j ∧ CryptoGrant scratch f s ∧ CryptoReturned r s t ∧
    t.regs 0 = 1 ∧ next j t

/-- On the signed third input the measured ECDSA value returns
through the selector, checker, base verifier and wrapper to CHECKSIG. -/
theorem signedSingle_verdict : SignedVerdictThrough (fun _ _ => True) := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ := signedSingle_crypto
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
  obtain ⟨g, result, issued, returned, value, state, reached, record, e, f,
    early, crypto, access, arguments, agrees, accepted, _⟩ := reply third
  have measured := signedSingle_request reached record early crypto access arguments
  refine ⟨g, result, issued, returned, value, state, reached, record, e, f,
    early, crypto, access, arguments, agrees, accepted, measured, ?_⟩
  intro fourth
  obtain ⟨resume, proof⟩ := measured.grant fourth
  obtain ⟨handler, finished⟩ := proof.returns crypto early reached invoke
  refine ⟨r, x, resume, handler, invoke, proof, finished, ?_, trivial⟩
  exact finished.value.trans (proof.value.trans (congrArg parseBit accepted))

end BtcLean.Impl.ISA.Spend.LegacyHashExample
