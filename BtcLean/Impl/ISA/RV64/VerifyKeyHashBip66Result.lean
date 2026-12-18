import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Entry

/-!
  # The RV64 BIP66 return value

  The common epilogue runs on either decision. The method is a
  byte of the supplied vector and is excluded by the independent
  strict DER rule.

  Checked claims:
  * The helper returns the BIP66 result for every represented vector.
  * The nonempty case tests the DER body independently of the method.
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

/-- Core's linked RV64 helper returns the independent encoding
bit, preserves the caller's registers and writes only its spills. -/
theorem returns (image : Linked m) (top : r 2 = encodingFrame)
    (range : Core.ScriptRange m (r 10) (r 11) xs)
    (readable : Span permissions.readable (r 10) xs.length)
    (apart : DisjointRead frame 32 (r 10) xs.length)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee)
    (even : r 1 &&& ~~~1 = r 1) :
    Returns permissions ⟨coreRV64IsValidSignatureEncodingBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧
      t.regs 10 = (if Der.isValidSignatureEncoding xs then 1 else 0) ∧
      t.mem = spills m r) := by
  obtain ⟨s, path, pc, live, value, mem⟩ := inspect image top range readable apart cell guard
  have ret := finish image live top even value guard
  apply Returns.prepend path
  have resume : (⟨coreRV64IsValidSignatureEncodingBase + 48, s.regs, spills m r⟩ : State) = s := by
    rw [← pc, ← mem]
  rw [resume] at ret
  exact ret

/-- For a nonempty signature, the strict test checks exactly the
bytes preceding its final method byte, whatever its value. -/
theorem returns_strict (image : Linked m) (top : r 2 = encodingFrame)
    (range : Core.ScriptRange m (r 10) (r 11) xs)
    (readable : Span permissions.readable (r 10) xs.length)
    (apart : DisjointRead frame 32 (r 10) xs.length)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee)
    (even : r 1 &&& ~~~1 = r 1) (nonempty : xs ≠ []) :
    Returns permissions ⟨coreRV64IsValidSignatureEncodingBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧
      t.regs 10 = (if Der.isStrict xs.dropLast then 1 else 0) ∧ t.mem = spills m r) := by
  rw [← Der.isValidSignatureEncoding_append_singleton xs.dropLast (xs.getLast nonempty),
    List.dropLast_append_getLast nonempty]
  exact returns image top range readable apart cell guard even

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
