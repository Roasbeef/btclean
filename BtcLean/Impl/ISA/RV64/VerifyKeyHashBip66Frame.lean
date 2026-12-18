import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Epilogue

/-!
  # RV64 encoding call preservation

  Only the nested scratch region and the status field may be
  written before the final guard check.

  Checked claims:
  * Neither the helper stores nor the status word alter the saved frame.
  * The helper restores the flag word and status pointer.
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

/-- The nested strict helper uses the 32 bytes immediately below
the encoding frame, within the retired scanner scratch space. -/
theorem inside (localFrame : Framed m heap frame 32) :
    Framed m heap deleteScratch 336 :=
  fun _ _ gap => localFrame _ _ (gap.storeField 208 32 (by decide))

/-- Writes to a region disjoint from the saved caller words
preserve the values consumed by the checked epilogue. -/
theorem keepSaved {p : Word} (save : EncodingSaved r m)
    (writes : Framed m heap p n) (disjoint : DisjointRead p n encodingFrame 96) :
    EncodingSaved r heap := by
  have same (off : Word) (fits : off.toNat + 8 ≤ 96) :
      readLE heap (encodingFrame + off) 8 = readLE m (encodingFrame + off) 8 := by
    apply writes
    simpa using disjoint.field off.toNat 8 fits
  simpa (disch := decide) only [EncodingSaved, same] using save

/-- The status report preserves the guard and every saved word. -/
theorem reported (ok : Bool) (save : EncodingSaved r m)
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    EncodingSaved r (report m ok) ∧ readLE (report m ok) 0x6028 8 = 0xc0ffee := by
  cases ok
  · have writes : Framed m (report m false) 0x4000 4 :=
      fun _ _ gap => gap.read_store _ _
    exact ⟨keepSaved save writes (away (by decide)),
      (writes _ _ (away (by decide))).trans guard⟩
  exact ⟨save, guard⟩

/-- The strict helper restores the saved argument, status pointer
and every register the enclosing encoder still needs. -/
theorem restored {u : Nat → Word} (live : EncodingLive r q)
    (mode : q 8 = argument flags) (status : q 18 = 0x4000) (back : GetOp.Restored q u) :
    EncodingLive r u ∧ u 8 = argument flags ∧ u 18 = 0x4000 := by
  obtain ⟨stack, cell, gp, tp, s7, s8, s9, s10, s11⟩ := live
  obtain ⟨_, top, global, thread, keep, _, pointer, guard, _, _, _, a, b, c, d, e⟩ := back
  exact ⟨⟨top.trans stack, guard.trans cell, global.trans gp, thread.trans tp,
    a.trans s7, b.trans s8, c.trans s9, d.trans s10, e.trans s11⟩,
    keep.trans mode, pointer.trans status⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
