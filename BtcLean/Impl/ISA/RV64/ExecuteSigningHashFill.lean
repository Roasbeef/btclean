import BtcLean.Impl.ISA.RV64.ExecuteSigningHashLoop

/-!
  # The complete driver result clear

  Checked claims:
  * The four groups cover exactly 32 bytes and exit at +78.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- Four rounds account for every store and exit with the original stack
and thread registers, writing only the 32 bytes above the driver's link. -/
theorem driverFill (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (safe : DisjointRead sp 32 btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (write : Span p.writable sp 32) (aligned : sp.toNat % 8 = 0)
    (cursor : r 5 = sp) (stop : r 6 = sp + 32) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 40, r, m⟩ (fun t =>
      t.pc = btcdRV64DoubleHashRawBase + 78 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = storeLE 32 m sp 0) := by
  have start : r 5 = sp + word 0 := cursor.trans (BitVec.add_zero _).symm
  obtain ⟨⟨pc0, r0, m0⟩, step0, pos0, top0, g0, cur0, end0, mem0⟩ :=
    driverRound (n := 0) mapped ex safe write aligned start stop (by decide) (by decide)
  dsimp only at pos0 mem0
  subst pc0 m0
  obtain ⟨⟨pc1, r1, m1⟩, step1, pos1, top1, g1, cur1, end1, mem1⟩ :=
    driverRound (n := 8) mapped ex safe write aligned cur0 end0 (by decide) (by decide)
  dsimp only at pos1 mem1
  subst pc1 m1
  obtain ⟨⟨pc2, r2, m2⟩, step2, pos2, top2, g2, cur2, end2, mem2⟩ :=
    driverRound (n := 16) mapped ex safe write aligned cur1 end1 (by decide) (by decide)
  dsimp only at pos2 mem2
  subst pc2 m2
  obtain ⟨⟨pc3, r3, m3⟩, step3, pos3, top3, g3, cur3, end3, mem3⟩ :=
    driverRound (n := 24) mapped ex safe write aligned cur2 end2 (by decide) (by decide)
  dsimp only at pos3 mem3
  subst pc3 m3
  have zero : storeLE 0 m sp 0 = m := by funext x; simp [storeLE]
  rw [zero] at step0
  exact ⟨_, ((step0.trans step1).trans step2).trans step3, rfl,
    top3.trans (top2.trans (top1.trans top0)), g3.trans (g2.trans (g1.trans g0)), rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
