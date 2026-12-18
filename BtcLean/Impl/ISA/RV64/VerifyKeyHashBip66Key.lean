import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Called
import BtcLean.Impl.ISA.RV64.VerifyKeyHashKeyCheck

/-!
  # The RV64 public key encoding gate under consensus flags

  The key-encoding call receives the original flag word even
  when DERSIG is set. Both policy tests are disabled.

  Checked claims:
  * The key gate reaches its successful epilogue under every consensus mask.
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

/-- With policy flags clear, WITNESS_PUBKEYTYPE, NULLFAIL and
CONST_SCRIPTCODE are all clear for every consensus setting. -/
theorem policies (f : Flags) :
    argument f >>> 15 &&& 1 = 0 ∧ argument f >>> 14 &&& 1 = 0 ∧
    argument f >>> 16 &&& 1 = 0 := by
  cases f
  decide +revert +kernel

/-- Both flag tests bypass their optional checks and reach the
successful epilogue without inspecting the key's encoding. -/
theorem keyEncoding
    (mapped : Text.Mapped coreRV64CheckPubKeyEncodingBase coreRV64CheckPubKeyEncoding m)
    (ex : TextAccess permissions coreRV64CheckPubKeyEncodingBase
      coreRV64CheckPubKeyEncoding.size)
    (top : r 2 = checkFrame) (mode : r 11 = argument flags)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64CheckPubKeyEncodingBase, r, m⟩ (fun t =>
      t.pc = coreRV64CheckPubKeyEncodingBase + 72 ∧ t.regs 2 = checkFrame + -32 ∧
      t.regs 16 = 0x6028 ∧ t.regs 10 = 1 ∧
      (∀ j, j ∈ [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] → t.regs j = r j) ∧
      t.mem = keySpills m r) := by
  rv_window mapped ex
  erw [cell, guard]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rv_stores mapped ex as saved with [top]
  rw [mode, (masks flags).2.2.1, ite_eq_left (by decide)]
  rv_window saved ex
  rw [mode, (policies flags).1, ite_eq_left (by decide)]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
