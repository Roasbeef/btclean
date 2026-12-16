import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCountReady

/-!
  # Setting up the RV64 SIGHASH_ALL input loop

  The caller reserves local pointers for the output number and
  sequence. It retains the selected input in x27 and uses x22 and
  x24 for the loop index and byte offset.

  Checked claims:
  * The first iteration begins at +312 with both cursors at zero.
  * The mode comparison and both output pointers occupy the actual
    slots used by the record writer.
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

/-- The four stores between the count join and the input loop. -/
def inputSetup (m : Memory) (i : Nat) : Memory :=
  let m := store64 m (hashFrame + 72) (word (104 * i))
  let m := store64 m (hashFrame + 32) (hashFrame + 152)
  let m := store64 m (hashFrame + 64) (hashFrame + 144)
  store64 m (hashFrame + 40) (-1)

/-- The original script, transaction, hash receiver, loop counters,
selected index and parser locals are live at each record start. -/
def InputRegs (entry : Nat → Word) (i j : Nat) (q : Nat → Word) : Prop :=
  q 2 = hashFrame ∧ q 3 = entry 3 ∧ q 4 = entry 4 ∧
  q 8 = entry 11 ∧ q 9 = hashFrame + 156 ∧ q 18 = hashFrame + 168 ∧ q 19 = 171 ∧
  q 20 = context ∧ q 21 = transaction ∧ q 22 = word j ∧ q 24 = word (104 * j) ∧
  q 27 = word i

/-- On SIGHASH_ALL the checked setup computes the two cursor
origins, the local pointers, the mode minus two and the selected offset. -/
theorem inputStart
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : r 2 = hashFrame) (gp : r 3 = q 3) (tp : r 4 = q 4)
    (script : r 8 = q 11) (idx : r 9 = word i) (ctx : r 20 = context)
    (tx : r 21 = transaction) (selected : r 27 = word i)
    (mode : readLE m (hashFrame + 8) 8 = 1) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 274, r, m⟩ (fun t =>
      t.pc = coreRV64SignatureHashBase + 312 ∧ InputRegs q i 0 t.regs ∧
      t.mem = inputSetup m i) := by
  have offset : word i * 104 = word (104 * i) := by
    rw [Nat.mul_comm, word, word, BitVec.ofNat_mul]
    rfl
  rv_window mapped ex
  rv_stores mapped ex as slots with [top, idx, offset]
  rw [top]
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, mode]
  refine ⟨writableAt (by decide), _, .refl, rfl, ?_, rfl⟩
  exact ⟨top, gp, tp, script, rfl, rfl, rfl, ctx, tx, rfl, rfl, selected⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
