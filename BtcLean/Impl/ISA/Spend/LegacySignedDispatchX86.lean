import BtcLean.Impl.ISA.Spend.KeyHashLegacyDispatchX86
import BtcLean.Impl.ISA.Spend.LegacySignedRecordX86

/-!
  # Signature argument agreement at the signed x86-64 checker

  Checked claims:
  * For the selected signed example every permitted scratch choice
    reaches a checker record containing the three signed operands.
  * The independent ECDSA value from this record equals the Script
    verdict. This does not assert a return from the checker.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open KeyHashFixture X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

/-- The signed third input reaches the actual checker, with no
assumption about a checker reply and the original scratch choices. -/
theorem signedSingle_dispatch :
    XLegacyDispatch signedSingle.tx 2 signedSingle.input signedSingle.hash
      signedSingle.signature signedSingle.key 0x83 true := by
  obtain ⟨passed, last, single, missing⟩ := signedSingle_fields
  have spent : signedCoins[2]? = some signedSingle.coin := rfl
  have runs := xLegacyDispatch signedSingle.limits rfl signedSingle.selected spent
    signedSingle.seq signedSingle.pk signedSingle.size signedSingle.same passed last single missing
  rw [signedSingle_accepts] at runs
  exact runs

/-- The same checked execution that supplied the digest also supplied
the checker record. Its three immutable byte strings give the true
Script verdict under the independent pure verification function. -/
theorem signedSingle_x86 :
    XDispatchThrough signedSingle.tx 2 signedSingle.input signedSingle.hash
      signedSingle.signature signedSingle.key 0x83 true fun _ _ d => SignedRecord d := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ := signedSingle_dispatch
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
  obtain ⟨g, result, issued, returned, value, state, reached, _⟩ := reply third
  refine ⟨g, result, issued, returned, value, state, reached, ?_⟩
  exact signedSingle_record reached.call returned
    (reached.payloads invoke step route copy built back choice done entry.encoding.parser ok view
      signedSingle.seq)

end BtcLean.Impl.ISA.Spend.LegacyHashExample
