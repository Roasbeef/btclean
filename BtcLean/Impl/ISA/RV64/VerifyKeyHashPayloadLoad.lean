import BtcLean.Impl.ISA.RV64.VerifyKeyHashHeaderReach

/-!
  # Signature payload loads in RV64 Core

  PUSHDATA1 has its own continuation while the other two header sizes
  share one block. Both read the two pointers and inline length again.

  Checked claims:
  * The independent header uses at most three bytes.
  * Either continuation reaches the payload capacity test with the original bounds.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

/-- The return path needs the builder frame, object, guard pointer and
the saved registers that were never spilled. -/
def BuilderBase (r q : Nat → Word) : Prop :=
  q 2 = builderFrame ∧ q 18 = pushObject ∧ q 21 = 0x6028 ∧
  ∀ j, j ∈ [3, 4, 24, 25, 26, 27] → q j = r j

/-- The payload loop keeps the original start, stop, length and its
sign-extended low word. The two lengths agree up to the element limit. -/
def PayloadRegs (r : Nat → Word) (ptr : Word) (n : Nat) (q : Nat → Word) : Prop :=
  BuilderBase r q ∧ q 9 = ptr ∧ q 19 = word n ∧ q 22 = word n ∧ q 23 = ptr + word n

/-- The independent header has one, two or three bytes throughout
the permitted signature domain. -/
theorem headerWidth (bound : signature.length ≤ 520) :
    1 ≤ (Spend.signatureHeader signature).length ∧
    (Spend.signatureHeader signature).length ≤ 3 := by
  rw [Spend.signatureHeader_length bound]
  split_ifs <;> decide

-- Both decoded load sequences produce the same payload registers.
local macro "finishPayloadLoads " held:ident length:ident vector:ident n:ident
    width:ident few:ident : tactic =>
  `(tactic|
    (have liveAt := $held
     have dst : _ = pushObject := liveAt.2.2.1
     obtain ⟨first, last, start, stop⟩ := $vector
     rw [liveAt.2.1, dst, first, ($length)]
     erw [last]
     refine ⟨stop, start, access (by decide), ?_⟩
     have fit : $width ≤ 3 := $few
     have bytes : (word $width).toNat = $width := by
       rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
     rw [BitVec.add_comm _ (word $n), BitVec.add_sub_cancel,
       Tokenizer.extend_small (by omega : $n < 2 ^ 31),
       Tokenizer.extend_small (by omega : $width < 2 ^ 31), bytes]
     refine ⟨_, .refl, ?_, ⟨⟨liveAt.1, dst, liveAt.2.2.2.1, ?_⟩, rfl, rfl, rfl, ?_⟩,
       rfl, rfl, rfl⟩
     · dsimp only
       have cap : (28 : Word).toNat = 28 := rfl
       rw [cap]
       split
       all_goals first | rfl | simp_all only [decide_eq_true_eq, not_le, not_lt]; omega
     · intro j hj
       have same := liveAt.2.2.2.2 j hj
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
       rcases hj with h | h | h | h | h | h <;> subst j <;> exact same
     · exact BitVec.add_comm (word $n) _))

/-- The direct push and PUSHDATA2 continuations load the same original
payload bounds and header length and reach the inline capacity test. -/
theorem loadDirect
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (held : BuildLive r array q) (length : readLE m (pushObject + 28) 4 = word width)
    (vector : SignatureHeader m array ptr n) (bound : n ≤ 520) (few : width ≤ 3) :
    CheckedArrives permissions ⟨coreRV64BuildSignatureScriptBase + 82, q, m⟩ (fun t =>
      t.pc = coreRV64BuildSignatureScriptBase + 106 ∧ PayloadRegs r ptr n t.regs ∧
      t.regs 14 = 28 ∧ t.regs 20 = word width ∧ t.mem = m) := by
  rv_window mapped ex
  finishPayloadLoads held length vector n width few

/-- The PUSHDATA1 continuation reaches the same capacity test with
the same payload bounds and inline header length. -/
theorem loadMedium
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (held : BuildLive r array q) (length : readLE m (pushObject + 28) 4 = word width)
    (vector : SignatureHeader m array ptr n) (bound : n ≤ 520) (few : width ≤ 3) :
    CheckedArrives permissions ⟨coreRV64BuildSignatureScriptBase + 288, q, m⟩ (fun t =>
      t.pc = coreRV64BuildSignatureScriptBase + 106 ∧ PayloadRegs r ptr n t.regs ∧
      t.regs 14 = 28 ∧ t.regs 20 = word width ∧ t.mem = m) := by
  rv_window mapped ex
  finishPayloadLoads held length vector n width few

/-- The linkage from either header continuation to the capacity test
preserves the original payload length and both pointers. -/
theorem loadPayload
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (held : BuildLive r array q) (length : readLE m (pushObject + 28) 4 = word width)
    (vector : SignatureHeader m array ptr n) (bound : n ≤ 520) (few : width ≤ 3) :
    CheckedArrives permissions ⟨headerLink n, q, m⟩ (fun t =>
      t.pc = coreRV64BuildSignatureScriptBase + 106 ∧ PayloadRegs r ptr n t.regs ∧
      t.regs 14 = 28 ∧ t.regs 20 = word width ∧ t.mem = m) := by
  unfold headerLink byWidth
  split_ifs <;> first
    | exact loadDirect mapped ex held length vector bound few
    | exact loadMedium mapped ex held length vector bound few

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
