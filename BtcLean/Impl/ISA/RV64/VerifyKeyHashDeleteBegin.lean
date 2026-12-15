import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteInit

/-!
  # The first iteration of the RV64 signature deletion loop

  The locking object holds 25 bytes, so the local result stays inline
  at initialization. Nothing has been copied or skipped yet.

  Checked claims:
  * The initialized iterator and first uncopied byte agree at the first opcode.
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

/-- At the copy step the previous cursor is the start of the next
range to keep. The iterator in memory supplies its end. -/
def DeleteRegs (r q : Nat → Word) (p : Word) (written removed : Nat) : Prop :=
  DeleteLive r q ∧ q 8 = p ∧ q 19 = word removed ∧ q 20 = 28 ∧
    q 22 = word written ∧ q 23 = checkFrame + 81 ∧ q 26 = deleteFrame + 60

/-- The actual length field selects the inline locking script. The
iterator and the first uncopied byte both start at offset zero. -/
theorem beginDelete
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (live : DeleteLive r q) (count : readLE m (checkFrame + 84) 4 = 25) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 60, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 114 ∧
      DeleteRegs r t.regs (checkFrame + 56) 0 0 ∧ t.mem = deleteInit m) := by
  obtain ⟨top, gp, tp, pat, obj⟩ := live
  rv_window mapped ex
  rw [obj]
  erw [count]
  refine ⟨access (by decide), ?_⟩
  rv_stores mapped ex as empty with [top]
  rv_window empty ex
  rv_stores empty ex as cursor with [top, obj]
  rv_window cursor ex
  rv_stores cursor ex as initialized with [top]
  rw [obj, top]
  exact ⟨_, .refl, rfl, ⟨⟨top, gp, tp, pat, obj⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
