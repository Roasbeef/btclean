import BtcLean.Impl.ISA.X86.EngineWitnessCloneOrigin
import BtcLean.Impl.ISA.X86.ExecuteSigningCursor

/-!
  # The two signing messages

  Checked claims:
  * The actual register stores and the subsequent working copy
    preserve all eight fields of the transaction header.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

/-- The working header stores the three mutable input words, the
mutable output count and the four fields fixed by the copied transaction. -/
structure SigningBody (body : TxBody) (m : Memory) (base inp count cap len : Word) : Prop where
  /-- The transaction version is preserved in the low four bytes. -/
  version : (readLE m base 4).truncate 32 = body.version.toBitVec
  /-- The current input table begins at the supplied pointer. -/
  inputs : readLE m (base + 8) 8 = inp
  /-- This is the current number of inputs. -/
  length : readLE m (base + 16) 8 = count
  /-- The capacity bounds the current input slice. -/
  capacity : readLE m (base + 24) 8 = cap
  /-- The output table retains its original allocation. -/
  outputs : readLE m (base + 32) 8 = CloneArray.outPtrs.address body.outputs.val.length
  /-- The output length may change independently of the allocation. -/
  size : readLE m (base + 40) 8 = len
  /-- The original output count is the output capacity. -/
  room : readLE m (base + 48) 8 = word body.outputs.val.length
  /-- The original lock time remains in the last four-byte field. -/
  lock : (readLE m (base + 56) 4).truncate 32 = body.lockTime.toBitVec

/-- Both new slices initially have the source length and capacity. -/
abbrev SigningOriginal (body : TxBody) (m : Memory) (base : Word) : Prop :=
  SigningBody body m base TxCopy.inputTable (word body.inputs.val.length)
    (word body.inputs.val.length) (word body.outputs.val.length)

/-- The eight spills reproduce the local transaction from the
registers returned by the copy helper. -/
theorem CloneReturn.localBody (ret : CloneReturn body y z) :
    SigningOriginal body (signingLocal z.mem signingSP z.regs) (signingSP + 144) := by
  obtain ⟨v, ip, n, c, op, l, k, t⟩ := ret.fields
  constructor
  all_goals
    simp (disch := decide) only [signingLocal, BitVec.add_assoc, BitVec.reduceAdd,
      DisjointRead.read_field, Btcd.RiscV.readLE_store32]
  · rw [v]
    simp
  exacts [(readLE_store64 _ _ _).trans ip, (readLE_store64 _ _ _).trans n,
    (readLE_store64 _ _ _).trans c, (readLE_store64 _ _ _).trans op,
    (readLE_store64 _ _ _).trans l, (readLE_store64 _ _ _).trans k,
    (Btcd.RiscV.readLE_store32 _ _ _).trans (by rw [t]; simp)]

private theorem lowWord (h : Memory) (x : Word) :
    (readLE h x 4).truncate 32 = (readLE h x 8).truncate 32 := by
  simp only [readLE]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (disch := omega)

/-- The four vector transfers preserve all fields, including both
four-byte scalars independently of their upper halves. -/
theorem SigningBody.copy {src dst inp len cap size : Word}
    (fields : SigningBody body m src inp len cap size) :
    SigningBody body (copyFields m src dst 8) dst inp len cap size := by
  have get := copyFields_slot m src dst 8 (by decide)
  refine ⟨?_, (get 1 (by decide)).trans fields.inputs, (get 2 (by decide)).trans fields.length,
    (get 3 (by decide)).trans fields.capacity, (get 4 (by decide)).trans fields.outputs,
    (get 5 (by decide)).trans fields.size, (get 6 (by decide)).trans fields.room, ?_⟩
  · refine Eq.trans ?_ fields.version
    rw [lowWord, lowWord m]
    have first := get 0 (by decide)
    change readLE _ (dst + 0#64) 8 = readLE m (src + 0#64) 8 at first
    rw [BitVec.add_zero, BitVec.add_zero] at first
    rw [first]
  refine Eq.trans ?_ fields.lock
  rw [lowWord, lowWord m]
  exact congrArg (fun x : Word => x.truncate 32) (get 7 (by decide))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
