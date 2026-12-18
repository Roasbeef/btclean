import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Nested

/-!
  # All RV64 encoding decisions

  The empty vector needs no payload. A nonempty one stays outside
  the two nested frames.

  Checked claims:
  * The combined prologue and optional call compute the independent encoding bit.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {p : Word} {xs : List UInt8}
  {i j a b : Nat} {ok : Bool}
open BtcLean.Script (Flags)
open VerifyWitness (away)
open VerifySequenceFixture (imageIndex executable kept)
open Scan (Framed)

variable {flags : Flags} {ptr address array : Word} {hash key : List UInt8}
  {s t : State} {n : Nat} {heap : Memory}

/-- The original nonempty payload survives the encoding frame's
stores, since it is disjoint from every low live span. -/
theorem retained (data : PayloadInput m ptr xs) (writes : Framed m heap deleteScratch 336) :
    PayloadInput heap ptr xs := by
  have gap := data.apart deleteScratch 336 (kept (by decide))
  exact ⟨data.pos, data.read, data.source.after fun _ hi => writes.byte gap hi, data.apart⟩

/-- The empty vector and disabled DERSIG cases skip the nested
call. Every other input uses the actual return from that call to
select the epilogue and determine the status update. -/
theorem run (caller : Caller m) (image : Linked m) (top : r 2 = checkFrame)
    (mode : r 11 = argument flags) (status : r 12 = 0x4000)
    (vector : SignatureHeader (firstSpills m r) (r 10) ptr xs.length)
    (data : 0 < xs.length → PayloadInput m ptr xs) (bound : xs.length ≤ 520)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64CheckSignatureEncodingBase, r, m⟩
      (Ready r m (allowed flags xs)) := by
  obtain ⟨a, path, selected, live, mem⟩ := select caller top mode status vector bound cell guard
  have write : Framed m a.mem deleteScratch 336 :=
    mem.symm ▸ encodingInside (signatureSpills_frame m r)
  have saved : EncodingSaved r a.mem := mem.symm ▸ signatureSpills_words m r
  by_cases need : required flags xs.length = true
  · have pos : 0 < xs.length := by
      simp only [required, Bool.and_eq_true, bne_iff_ne] at need
      exact Nat.zero_lt_of_ne_zero need.2
    obtain ⟨t, steps, exit, regs, heap, frame, keep, last⟩ :=
      nested ⟨path.mapped caller.1 caller.2.2, caller.2⟩
        ⟨path.mapped image.1 image.2.2, image.2⟩ selected need live saved
        (retained (data pos) write) ((write _ _ (away (by decide))).trans cell)
        ((write _ _ (away (by decide))).trans guard)
    exact ⟨t, path.trans steps, exit, regs, heap, deleteFrames write frame, keep, last⟩
  rw [Selected, ite_eq_right need] at selected
  rw [allowed, ite_eq_right need]
  exact ⟨a, path, selected, live, a.mem, write, saved, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
