import BtcLean.Impl.ISA.RV64.VerifyKeyHashZeroMove

/-!
  # The inline RV64 prevector insertion frame

  Both the marker and the PUSHDATA1 length byte enter this routine.
  The received vector has length zero or one, respectively.

  Checked claims:
  * The linked routine reads the actual inline length and stays inline.
  * All seven saved words can be read back and all other frames survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable {k : Word}

/-- The inline script in the signature helper's second local object. -/
def pushObject : Word := checkFrame + 88

/-- The nested insertion reserves 64 bytes below the builder. -/
def insertFrame : Word := builderFrame + -64

/-- The insertion saves five nonvolatile registers, its return address
and a copy of the thread guard before calling memmove. -/
def InsertSaved (r : Nat → Word) (m : Memory) : Prop :=
  readLE m (insertFrame + 56) 8 = r 1 ∧ readLE m (insertFrame + 48) 8 = r 8 ∧
  readLE m (insertFrame + 40) 8 = r 9 ∧ readLE m (insertFrame + 32) 8 = r 18 ∧
  readLE m (insertFrame + 24) 8 = r 19 ∧ readLE m (insertFrame + 16) 8 = r 20 ∧
  readLE m (insertFrame + 8) 8 = 0xc0ffee

/-- The insertion writes these seven words in its prologue. -/
def insertSave (m : Memory) (r : Nat → Word) : Memory :=
  let m := store64 m (insertFrame + 16) (r 20)
  let m := store64 m (insertFrame + 8) 0xc0ffee
  let m := store64 m (insertFrame + 48) (r 8)
  let m := store64 m (insertFrame + 24) (r 19)
  let m := store64 m (insertFrame + 56) (r 1)
  let m := store64 m (insertFrame + 40) (r 9)
  store64 m (insertFrame + 32) (r 18)

/-- The saved words can all be recovered from the prevector frame. -/
theorem insertSave_words (m : Memory) (r : Nat → Word) :
    InsertSaved r (insertSave m r) := by
  simp (disch := decide) only [InsertSaved, insertSave, store64, DisjointRead.read_field,
    Scan.read_eight, true_and]

/-- The nested save sequence leaves the builder and both objects untouched. -/
theorem insertSave_frame (m : Memory) (r : Nat → Word) :
    Framed m (insertSave m r) insertFrame 64 := by
  unfold insertSave
  iterate 7
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The object, source byte, guard pointer and unspilled registers
survive across the call to the library. -/
def InsertLive (r q : Nat → Word) : Prop :=
  q 2 = insertFrame ∧ q 8 = pushObject ∧ q 19 = r 12 ∧ q 20 = 0x6028 ∧
  ∀ j, j ∈ [3, 4, 21, 22, 23, 24, 25, 26, 27] → q j = r j

/-- On an empty or one-byte script, the linked insertion stores its
caller state and reads the length from the inline object. -/
theorem saveInsert
    (mapped : Text.Mapped coreRV64PrevectorInsertBase coreRV64PrevectorInsert m)
    (ex : TextAccess permissions coreRV64PrevectorInsertBase coreRV64PrevectorInsert.size)
    (top : r 2 = builderFrame) (dst : r 10 = pushObject)
    (endAt : r 11 = pushObject + k) (small : k = 0 ∨ k = 1)
    (size : readLE m (pushObject + 28) 4 = k)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64PrevectorInsertBase, r, m⟩ (fun t =>
      t.pc = coreRV64PrevectorInsertBase + 42 ∧ InsertLive r t.regs ∧
      t.regs 10 = pushObject ∧ t.regs 11 = pushObject + k ∧ t.regs 14 = 28 ∧
      t.regs 15 = k ∧ t.mem = insertSave m r) := by
  rv_window mapped ex
  rv_stores mapped ex as initial with [top]
  rw [dst]
  refine ⟨access (by decide), access (by decide), ?_⟩
  change readLE m (coreRV64PrevectorInsertBase + 9745388#64) 8 = 0x6028 at cell
  have ext : DisjointRead (builderFrame + (-64 + 16)) 8
      (coreRV64PrevectorInsertBase + 9745388#64) 8 := away (by decide)
  rw [ext.read_store, cell]
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, guard, size]
  rv_stores initial ex as saved with [top]
  have low : (k.truncate 32).signExtend 64 = k := by rcases small with rfl | rfl <;> rfl
  have fits : ¬ decide ((28 : Word).toNat < k.toNat) = true := by
    rcases small with rfl | rfl <;> decide
  rw [low, ite_eq_right fits]
  refine ⟨_, .refl, rfl, ⟨rfl, dst, rfl, rfl, ?_⟩, dst, endAt, rfl, rfl, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
