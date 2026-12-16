import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterPointPath

/-!
  # The RV64 empty script call for a nonselected input

  A nonselected record uses a zero-length script regardless of the
  original unlocking bytes. Core initializes an empty temporary and
  forwards zero to the linked CompactSize writer.

  Checked claims:
  * The comparison distinguishes all transaction input positions.
  * Every nonselected position enters the helper with count zero.
  * The script length loaded after the call is zero.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}


/-- The stores in the nonselected branch clear the temporary script. -/
def zeroScript (m : Memory) : Memory :=
  let m := store64 m (hashFrame + 504) 0
  let m := store64 m (hashFrame + 512) 0
  let m := store64 m (hashFrame + 520) 0
  store64 m (hashFrame + 528) 0

/-- The length field is the high half of the final cleared word. -/
theorem zeroScript_length (m : Memory) :
    readLE (zeroScript m) (hashFrame + 532) 4 = 0 := by
  have high (h : Memory) (a : Word) : readLE (store64 h a 0) (a + 4) 4 = 0 := by
    have addr (i : Nat) : a + 4 + BitVec.ofNat 64 i - a = 4 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, BitVec.add_comm a, BitVec.add_sub_cancel]
    simp (config := { decide := true }) only [readLE, store64, storeLE, addr, ↓reduceIte]
  exact high _ (hashFrame + 528)

/-- No store initializing the script reaches the receiver or the
live slots below the temporary area. -/
theorem zeroScript_frame (m : Memory) :
    Framed m (zeroScript m) (hashFrame + 72) 536 := by
  intro a n gap
  unfold zeroScript
  exact ((gap.storeField 456 8 (by decide)).read_store _ _).trans
    (((gap.storeField 448 8 (by decide)).read_store _ _).trans
      (((gap.storeField 440 8 (by decide)).read_store _ _).trans
        ((gap.storeField 432 8 (by decide)).read_store _ _)))

/-- Comparing the two cursor registers distinguishes any two
positions in the bounded input vector. -/
theorem compareIndex (chosen : i < 2 ^ 15) (walk : j < 2 ^ 15) :
    word i = word j ↔ i = j := by
  constructor
  · intro same
    have a : (word i).toNat = i := Nat.mod_eq_of_lt (by omega)
    have b : (word j).toNat = j := Nat.mod_eq_of_lt (by omega)
    rw [same, b] at a
    exact a.symm
  exact congrArg word

/-- When the loop is on a different input, the machine enters
the linked count encoder with zero and a cleared temporary. -/
theorem skipCall
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (regs : InputRegs q i j r) (chosen : i < 2 ^ 15) (walk : j < 2 ^ 15)
    (other : j ≠ i) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 588, r, m⟩ (fun t =>
      t.pc = coreRV64WriteCompactSizeBase ∧ t.regs 1 = coreRV64SignatureHashBase + 618 ∧
      t.regs 10 = context ∧ t.regs 11 = 0 ∧ InputRegs q i j t.regs ∧
      t.mem = zeroScript m) := by
  obtain ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩ := regs
  rv_window mapped ex
  have ne : word i ≠ word j := mt (compareIndex chosen walk).mp (Ne.symm other)
  rw [selected, index, ite_eq_right (by simpa using ne)]
  rv_window mapped ex
  rv_stores mapped ex as cleared with [top]
  exact ⟨_, .refl, rfl, rfl, ctx, rfl,
    ⟨top, gp, tp, script, localPtr, pointer, op, ctx, tx, index, offset, selected⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
