import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Answer

/-!
  # The encoding status and the original script data

  The encoding check can change the four-byte error word. The
  script code and the two vectors remain live for the caller.

  Checked claims:
  * Both encoding outcomes preserve the caller's actual script and vector ownership.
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

open VerifyWitness (sp)
open VerifySequenceFixture (live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Reporting an encoding failure leaves the two vector entries,
the script code, the checker, the guard and the helper saves intact. -/
theorem afterStatus (memory : CodeMemory hash xs key ptr address array r m)
    (size : hash.length = 20) (writes : Framed m heap 0x4000 4) :
    CodeMemory hash xs key ptr address array r heap := by
  have old := memory.store
  have low : DisjointRead 0x4000 4 (sp + 56) 24 := away (by decide)
  have store : Store permissions live heap (sp + 56)
      [(ptr, xs), (address, key)] array 4 (reader 20) 20 :=
    ⟨old.pos, old.fits, old.header.after fun i hi => writes _ _ (low.field i 8 hi),
      old.afterReads fun _ _ _ sep => writes _ _ (sep _ _ (kept (by decide))), old.reader⟩
  have save : CheckSaved r heap := by
    unfold Framed at writes
    simpa (disch := exact away (by decide)) only [CheckSaved, writes] using memory.saved
  have limit : (Spend.keyHashCode hash xs).length ≤ 25 := by
    rw [Spend.keyHashCode_length size]
    split <;> decide
  have apart : DisjointRead 0x4000 4 (lockAt 0) 25 := away (by decide)
  refine ⟨save, (writes _ _ (away (by decide))).trans memory.guard,
    (writes _ _ (away (by decide))).trans memory.version,
    (writes _ _ (away (by decide))).trans memory.length,
    memory.code.after fun _ hi => writes.byte apart (hi.trans_le limit), store, ?_⟩
  intro p hp
  have gap : DisjointRead 0x4000 4 p 1 := by
    apply away
    have start : (0x4000 : Word).toNat = 0x4000 := rfl
    unfold staticByte at hp
    omega
  simpa [word] using
    (writes.byte gap (by decide : 0 < 1)).trans (by simpa [word] using memory.image p hp)

/-- The caller can read the same two vectors and script code
after either measured encoding outcome. -/
theorem preserved (memory : CodeMemory hash xs key ptr address array r m)
    (size : hash.length = 20) (result : Returned flags xs q m t) :
    CodeMemory hash xs key ptr address array r t.mem := by
  obtain ⟨heap, writes, final⟩ := result.2.2.2.2
  have next := memory.after writes size
  rw [final]
  cases allowed flags xs
  · exact afterStatus next size (fun _ _ gap => gap.read_store _ _)
  exact next

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
