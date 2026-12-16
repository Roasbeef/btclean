import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterInputCursor
import BtcLean.Impl.ISA.Core.LegacyInputProgress

/-!
  # Setting up the RV64 legacy writer after the effective count

  Setup uses the selected transaction index even when the serialized
  position starts and ends at zero under ANYONECANPAY.

  Checked claims:
  * Both origins, both pointers and the comparison come from the linked setup.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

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
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)

/-- The register value after subtracting two from the low five bits
of the method with RV64 word arithmetic. -/
def comparison (method : UInt8) : Word :=
  (((word method.toNat &&& 31) + (-2)).truncate 32).signExtend 64

/-- The caller spills the selected offset, two local pointers and
the comparison used when choosing whether to clear the sequence. -/
def setup (method : UInt8) (m : Memory) (i : Nat) : Memory :=
  let m := store64 m (hashFrame + 72) (word (104 * i))
  let m := store64 m (hashFrame + 32) (hashFrame + 152)
  let m := store64 m (hashFrame + 64) (hashFrame + 144)
  store64 m (hashFrame + 40) (comparison method)

/-- The checked setup preserves the original index and initializes
both effective input cursors to zero for every method. -/
theorem beginLoop
    (mapped : Text.Mapped coreRV64SignatureHashBase coreRV64SignatureHash m)
    (ex : TextAccess permissions coreRV64SignatureHashBase coreRV64SignatureHash.size)
    (top : r 2 = hashFrame) (gp : r 3 = q 3) (tp : r 4 = q 4)
    (script : r 8 = q 11) (idx : r 9 = word i) (ctx : r 20 = context)
    (tx : r 21 = transaction) (selected : r 27 = word i)
    (mode : readLE m (hashFrame + 8) 8 = word method.toNat &&& 31) :
    CheckedArrives permissions ⟨coreRV64SignatureHashBase + 274, r, m⟩ (fun t =>
      t.pc = coreRV64SignatureHashBase + 312 ∧ InputRegs q i 0 t.regs ∧
      t.mem = setup method m i) := by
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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
