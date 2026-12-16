import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubFrame

/-!
  # The RV64 public key verifier prologue

  The first byte comes from the checker's local copy. The linked
  instructions mask the byte after subtraction before choosing
  between the short key path and the remaining tags.

  Checked claims:
  * The first branch selects exactly tags 2 and 3.
  * The stack, guard address, signature and digest pointers survive.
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

/-- The local stack and guard addresses and the values needed to
restore every callee-saved register that has no spill slot. -/
def PubLive (r q : Nat → Word) : Prop :=
  q 2 = pubFrame ∧ q 9 = 0x6028 ∧ q 3 = r 3 ∧ q 4 = r 4 ∧
  q 21 = r 21 ∧ q 22 = r 22 ∧ q 23 = r 23 ∧ q 24 = r 24 ∧
  q 25 = r 25 ∧ q 26 = r 26 ∧ q 27 = r 27

/-- Until the SEC1 call, the three arguments reside in registers
8, 18 and 14 and the verifier has not overwritten its return link. -/
def PubArgs (r q : Nat → Word) : Prop :=
  PubLive r q ∧ q 8 = deleteFrame + 8 ∧ q 18 = hashResult ∧ q 14 = checkedKey ∧ q 1 = r 1

/-- The first linked branch reads the copied key, saves the caller
and takes the short-key edge if and only if the tag is 2 or 3. -/
theorem pubStart {tag : UInt8}
    (mapped : Text.Mapped coreRV64PubKeyVerifyBase coreRV64PubKeyVerify m)
    (ex : TextAccess permissions coreRV64PubKeyVerifyBase coreRV64PubKeyVerify.size)
    (top : r 2 = deleteFrame) (pub : r 10 = checkedKey) (dst : r 11 = hashResult)
    (vec : r 12 = deleteFrame + 8) (first : readLE m checkedKey 1 = word tag.toNat)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64PubKeyVerifyBase, r, m⟩ (fun t =>
      t.pc = coreRV64PubKeyVerifyBase + (if tag = 2 ∨ tag = 3 then 174 else 52) ∧
      PubArgs r t.regs ∧ t.regs 15 = word tag.toNat ∧ t.regs 10 = 1 ∧
      t.mem = pubSave m r) := by
  change readLE m (coreRV64PubKeyVerifyBase + (7069714#64 + -380)) 8 = _ at cell
  rv_window mapped ex
  rv_stores mapped ex as stored with [top]
  rw [pub]
  refine ⟨access (by decide), access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, first, cell, guard]
  refine ⟨access (by decide), ?_⟩
  rv_stores stored ex as current with []
  simp only [decide_eq_true_eq, (tagTests tag).1]
  split <;>
    exact ⟨_, .refl, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      vec, dst, rfl, rfl⟩, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
