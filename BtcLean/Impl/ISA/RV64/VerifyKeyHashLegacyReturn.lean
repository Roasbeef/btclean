import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyChoice

/-!
  # The common RV64 SignatureHash return

  Both legacy result paths rejoin at the same guard check. The
  epilogue reloads the result pointer, the link and every saved
  register from the frame before returning to the checker.

  Checked claims:
  * The linked routine restores the ABI and returns the destination.
  * The guard comparison and final return preserve the digest bytes.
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


open Core.Legacy (caller)
open Script.Sighash (isSingle)

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {hash signature key : List UInt8}
  {method : UInt8} {s t u v w : State}

private theorem hashGuard
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : q 2 = hashFrame) (canary : readLE m (hashFrame + 712) 8 = 0xc0ffee)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 788, q, m⟩ (fun t =>
      t.pc = coreRV64SignatureHashBase + 810 ∧ t.mem = m ∧
      t.regs 2 = hashFrame ∧ t.regs 3 = q 3 ∧ t.regs 4 = q 4) := by
  change readLE m (coreRV64SignatureHashBase + 7026854#64) 8 = _ at cell
  rv_window mapped ex
  rw [top]
  erw [cell]
  rw [canary, guard]
  iterate 3 refine ⟨access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl⟩

private theorem hashRestore
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : q 2 = hashFrame) (gp : q 3 = r 3) (tp : q 4 = r 4) (saved : HashSaved r m)
    (stack : r 2 = deleteFrame) (even : r 1 &&& ~~~1 = r 1) :
    Returns permissions ⟨coreRV64SignatureHashBase + 810, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = r 10 ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64SignatureHashBase coreRV64SignatureHash.size) :=
    Need.some.mpr ex
  obtain ⟨link, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, _, result, _⟩ := saved
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [top]
  iterate 14 refine ⟨access (by decide), ?_⟩
  rw [link, even, result, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
  exact ⟨rfl, ⟨rfl, stack.symm, gp, tp, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, trivial⟩

/-- Given the original slots, the second guard read agrees with the
first and the routine returns through the actual saved link. -/
theorem hashReturn
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : q 2 = hashFrame) (gp : q 3 = r 3) (tp : q 4 = r 4) (saved : HashSaved r m)
    (stack : r 2 = deleteFrame) (even : r 1 &&& ~~~1 = r 1)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64SignatureHashBase + 788, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = r 10 ∧ t.mem = m) := by
  have copy := saved
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, canary, _⟩ := copy
  obtain ⟨a, path, pc, mem, here, global, thread⟩ := hashGuard mapped ex top canary cell guard
  have ret := hashRestore mapped ex here (global.trans gp) (thread.trans tp) saved stack even
  apply Returns.prepend path
  have atRet : (⟨coreRV64SignatureHashBase + 810, a.regs, m⟩ : State) = a := by
    rw [← pc, ← mem]
  rw [atRet] at ret
  exact ret

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
