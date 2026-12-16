import BtcLean.Impl.ISA.X86.VerifyUnlockAllCtor

/-!
  # The ordinary writer's x86-64 caller frame

  The constructor link and its nested guard slot lie below
  the writer's locals. The final cleared context word ends at
  the byte immediately before SignatureHash's own guard.

  Checked claims:
  * The receiver has thirteen zero words at the constructor CALL.
  * The flag stores and context clear preserve all reads outside the frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}

/-- The constructor guard sits sixteen bytes below its return word. -/
def writerLow : Word := writerLink - 16

private theorem cleared (m : Memory) :
    Scan.Framed m (repeatWord m writerContext 13 0) writerContext 104 := by
  intro a n gap
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => gap j (by omega))]
    exact congrArg (fun x : BitVec 8 => readLE m a n ||| (x.zeroExtend 64 <<< (8 * n)))
      (repeatWord_outside (gap n (by omega)))

/-- Reading a four-byte stack store returns precisely the saved
low word, including the implicit zero extension. -/
theorem readWriterWord (m : Memory) (a v : Word) :
    readLE (storeLE 4 m a v) a 4 = (v.truncate 32).zeroExtend 64 := by
  apply Core.Legacy.Field.read4
  intro j hj
  have off : (a + word j - a).toNat = j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [storeLE, off, ite_eq_left hj]

/-- The complete clear, ALL flags and pushed link stay below the
guard and the six saved registers. -/
theorem WriterCtor.frame (h : WriterCtor d ctor) :
    Scan.Framed d.mem ctor.mem writerLow 752 := by
  intro a n gap
  have link : DisjointRead writerLink 8 a n := gap.storeField 16 8 (by decide)
  have mask : DisjointRead (hashSP + 64) 4 a n := gap.storeField 88 4 (by decide)
  have obj : DisjointRead writerContext 104 a n := gap.storeField 648 104 (by decide)
  have mode : DisjointRead (hashSP + 40) 4 a n := gap.storeField 64 4 (by decide)
  rw [h.mem]
  exact (link.read_store ..).trans ((mask.read_store ..).trans
    ((cleared _ _ _ obj).trans (mode.read_store ..)))

/-- Both flags, all thirteen zero words and the actual return slot are
read from the memory reached by the constructor CALL. -/
theorem WriterCtor.locals (h : WriterCtor d ctor) :
    readLE ctor.mem writerLink 8 = coreAMD64SignatureHashBase + 230 ∧
    (readLE ctor.mem (hashSP + 40) 4).truncate 32 = 0xffffffff ∧
    readLE ctor.mem (hashSP + 64) 4 = 0 ∧
    ∀ j : Nat, j < 13 → readLE ctor.mem (writerContext + word (8 * j)) 8 = 0 := by
  rw [h.mem, writerMemory, allCallFrame]
  have link : DisjointRead (hashSP - 8) 8 (hashSP + 40) 4 :=
    separate (by decide) (by decide) (by decide)
  have mode : DisjointRead (hashSP + 64) 4 (hashSP + 40) 4 :=
    separate (by decide) (by decide) (by decide)
  have context : DisjointRead writerContext 104 (hashSP + 40) 4 :=
    separate (by decide) (by decide) (by decide)
  have flag : DisjointRead (hashSP - 8) 8 (hashSP + 64) 4 :=
    separate (by decide) (by decide) (by decide)
  refine ⟨Scan.read_eight .., ?_, ?_, ?_⟩
  · rw [link.read_store, mode.read_store, cleared _ _ _ context, allLocal]
    exact Btcd.RiscV.readLE_store32 ..
  · rw [flag.read_store, readWriterWord]
    rfl
  intro j hj
  have a : DisjointRead (hashSP - 8) 8 writerContext 104 :=
    separate (by decide) (by decide) (by decide)
  have b : DisjointRead (hashSP + 64) 4 writerContext 104 :=
    separate (by decide) (by decide) (by decide)
  rw [word, (a.field (8 * j) 8 (by omega)).read_store, (b.field (8 * j) 8 (by omega)).read_store]
  exact repeatWord_read _ _ (by decide) hj

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
