import BtcLean.Impl.ISA.Spend.LegacySignedVerdictX86
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchFresh

/-!
  # The signed x86-64 CHECKSIG result allocation

  Checked claims:
  * The same verifier history retains the original caller and engine.
  * The returned true bit reaches the one-byte allocation and admits
    an independent runtime response for each private stack choice.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Script KeyHashFixture X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

/-- Continue the measured verdict at the original CHECKSIG handler.
Its program, engine, stack depth and selected signature all come
from this same sequence of calls. -/
theorem SignedVerdictThrough.advance {P Q : X86.State → X86.State → Prop}
    (path : SignedVerdictThrough P)
    (next : let input := signedSingle.input
            let sig := input.scriptSig.code.val
            let h := signedSingle.hash
            let m := verifierMemory signedSingle.tx.body 2 input sig h
            ∀ {z a j t : X86.State},
              CheckSigCall m sig h signedSingle.signature signedSingle.key z a →
              CheckSigCode a.mem → FromConstructor m 2 sig h a.mem →
              DispatchHandler a t signedSingle.signature →
              t.regs 0 = 1 → P j t → Q j t) :
    SignedVerdictThrough Q := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ := path
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro orig a caller mapped fixed ⟨s, t, u, out, method, entry, run⟩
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
    early, crypto, access, arguments, agrees, accepted, measured, more⟩ := reply third
  refine ⟨g, result, issued, returned, value, state, reached, record, e, f,
    early, crypto, access, arguments, agrees, accepted, measured, ?_⟩
  have before := reached.before find ask answer path removal hashAt cut req issued returned
  intro fourth
  obtain ⟨r', x', resume, handler, invoke', proof, finished, bit, prior⟩ := more fourth
  have restored := finished.handler proof crypto early reached before invoke step call route
    copy built back choice done entry.encoding.parser caller
  exact ⟨r', x', resume, handler, invoke', proof, finished, bit,
    next caller mapped fixed restored bit prior⟩

/-- The allocation response remains independent of the verifier's
private stack choice, with the actual type, link and zero byte. -/
def SignedTrueThrough (next : X86.State → X86.State → X86.State → Prop) : Prop :=
  SignedVerdictThrough fun _ t => ∃ k, TrueRequest signedSingle.signature t k ∧
    ∀ scratch, ∃ g, TrueGrant scratch k g ∧ next t k g

/-- The signed input takes both true branches and calls newobject.
Every admitted allocation response returns the fresh zeroed byte. -/
theorem signedSingle_handler : SignedTrueThrough (fun _ _ _ => True) := by
  have valid := (List.getElem?_eq_some_iff.mp signedSingle.selected).choose
  have fit := signedSingle.limits.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ok := (verifierInstalled valid fit signedSingle.seq signedSingle.size signedSingle.input).1
  apply SignedVerdictThrough.advance signedSingle_verdict
  dsimp only
  intro z a j t call code _ entered bit _
  obtain ⟨k, request⟩ := entered.request bit code call ok
  refine ⟨k, request, fun scratch => ?_⟩
  obtain ⟨g, grant⟩ := request.grant scratch
  exact ⟨g, grant, trivial⟩

end BtcLean.Impl.ISA.Spend.LegacyHashExample
