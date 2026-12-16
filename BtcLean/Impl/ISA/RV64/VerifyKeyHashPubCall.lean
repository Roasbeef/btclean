import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubWidth

/-!
  # The linked RV64 SEC1 parser call

  The context comes from two loads through a relocated pointer.
  The key still resides in the checker frame. The destination is
  the first of the two disjoint objects in the verifier frame.

  Checked claims:
  * The call enters the pinned parser with all four ABI arguments.
  * The saved link points at the zero-result branch.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

/-- The signature, digest, context cell and key object survive the
parser call in the callee-saved registers. -/
def PubHeld (r q : Nat → Word) : Prop :=
  PubLive r q ∧ q 8 = deleteFrame + 8 ∧ q 18 = hashResult ∧
  q 19 = coreRV64SecpContextSlotBase ∧ q 20 = pubObject

/-- The four arguments at the SEC1 parser entry use the loaded
context, the local output, the checker's key and its actual size. -/
def PubParseEntry (r : Nat → Word) (key : List UInt8) (t : State) : Prop :=
  t.pc = coreRV64SecpPubKeyParseBase ∧ t.regs 1 = coreRV64PubKeyVerifyBase + 124 ∧
  t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = pubObject ∧
  t.regs 12 = checkedKey ∧ t.regs 13 = word key.length ∧ PubHeld r t.regs

/-- The actual pointer loads and linked jal supply the complete
SEC1 entry. All memory still agrees with the prologue. -/
theorem pubParseCall
    (mapped : Text.Mapped coreRV64PubKeyVerifyBase coreRV64PubKeyVerify m)
    (ex : TextAccess permissions coreRV64PubKeyVerifyBase coreRV64PubKeyVerify.size)
    (args : PubArgs r q) (width : q 13 = word key.length)
    (got : readLE m coreRV64SecpContextGOTBase 8 = coreRV64SecpContextSlotBase)
    (slot : readLE m coreRV64SecpContextSlotBase 8 = coreRV64SecpContextBase) :
    CheckedArrives permissions ⟨coreRV64PubKeyVerifyBase + 100, q, m⟩
      (fun t => PubParseEntry r key t ∧ t.mem = m) := by
  obtain ⟨live, vec, dst, pub, _⟩ := args
  rv_window mapped ex
  change readLE m (coreRV64PubKeyVerifyBase + 7079414#64) 8 = _ at got
  erw [got, slot]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [live.1, pub]
  exact ⟨_, .refl, ⟨rfl, rfl, rfl, rfl, rfl, width, live, vec, dst, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
