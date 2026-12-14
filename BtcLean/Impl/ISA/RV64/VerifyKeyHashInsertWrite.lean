import BtcLean.Impl.ISA.RV64.VerifyKeyHashInsertMove

/-!
  # Writing an inline signature header byte on RV64

  The store to the size field precedes the load through the original
  byte reference. Both locations must be live and separate.

  Checked claims:
  * The referenced byte is readable after the inline size changes.
  * The actual writes increment the size and append precisely that byte.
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

variable {k src : Word} {q : Nat → Word}

/-- A referenced byte is readable and outside the nested frame and object. -/
def InsertByte (src : Word) : Prop :=
  DataAccess permissions.readable src 1 ∧ DisjointRead insertFrame 64 src 1 ∧
  DisjointRead pushObject 32 src 1

/-- Each of the three possible marker positions is a separate readable byte. -/
theorem markerByte (n : Nat) : InsertByte (markerSlot n) := by
  unfold markerSlot byWidth
  split_ifs <;> exact ⟨access (by decide), away (by decide), away (by decide)⟩

/-- The suffix is empty. The only writes to the object are its size and
the byte immediately after its original contents. -/
def insertWrite (m : Memory) (src k : Word) : Memory :=
  storeLE 1 (storeLE 4 m (pushObject + 28) (k + 1)) (pushObject + k) (readLE m src 1)

/-- The two stores affect only the inline prevector object. -/
theorem insertWrite_frame (m : Memory) (src : Word) (small : k = 0 ∨ k = 1) :
    Framed m (insertWrite m src k) pushObject 32 := by
  apply Framed.write (by rcases small with rfl | rfl <;> decide)
  apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- After the zero-count move the actual insertion reads its argument,
increments the inline size, and stores the byte at the old end. -/
theorem writeInline (mapped : Text.Mapped coreRV64PrevectorInsertBase coreRV64PrevectorInsert m)
    (ex : TextAccess permissions coreRV64PrevectorInsertBase coreRV64PrevectorInsert.size)
    (kept : InsertLive r q) (dst : q 18 = pushObject + k) (small : k = 0 ∨ k = 1)
    (size : readLE m (pushObject + 28) 4 = k) (byte : InsertByte (r 12)) :
    CheckedArrives permissions ⟨coreRV64PrevectorInsertBase + 76, q, m⟩ (fun t =>
      t.pc = coreRV64PrevectorInsertBase + 90 ∧ InsertLive r t.regs ∧
      t.mem = insertWrite m (r 12) k) := by
  rv_window mapped ex
  rw [kept.2.1, size]
  refine ⟨access (by decide), ?_⟩
  have step : (((k.truncate 32).signExtend 64 + 1).truncate 32).signExtend 64 = k + 1 := by
    rcases small with rfl | rfl <;> rfl
  rw [step]
  rv_stores mapped ex as saved with []
  rw [kept.2.2.1, dst]
  erw [(byte.2.2.storeField 28 4 (by decide)).read_store]
  refine ⟨byte.1, ?_, _, .refl, rfl, ⟨kept.1, kept.2.1, kept.2.2.1, kept.2.2.2.1, ?_⟩, rfl⟩
  · rcases small with rfl | rfl <;> exact writableAt (by decide)
  intro j hj
  have same := kept.2.2.2.2 j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact same

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
