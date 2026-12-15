import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadMove

/-!
  # The RV64 signature size update

  The same four-byte add handles an inline count through three and an
  external count biased by 29. Both fit in the signed low word.

  Checked claims:
  * The updated size and loop cursors account for the whole payload.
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

variable {dst : Word}

/-- Updating the size changes only the four size bytes. The old
count already includes the storage bias when the object grew. -/
def payloadCount (m : Memory) (count : Nat) : Memory :=
  storeLE 4 m (pushObject + 28) (word count)

/-- The index just past a nonempty, bounded element differs from
the first index, even when the base address is arbitrary. -/
theorem payloadDistinct (ptr : Word) (pos : 0 < n) (bound : n ≤ 520) :
    ptr + word n ≠ ptr := by
  have diff := (Core.Copy.ptr_eq ptr (n := n) (by omega) (Nat.zero_le n)).not.mpr pos.ne'
  simpa [word] using diff

/-- The common update adds the payload length to the represented count.
The source is nonempty so the next instruction starts the copy loop. -/
theorem countPayload
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (regs : PayloadRegs r ptr n q) (cursor : q 8 = dst)
    (old : readLE m (pushObject + 28) 4 = word width) (few : width ≤ 32)
    (pos : 0 < n) (bound : n ≤ 520) :
    CheckedArrives permissions ⟨coreRV64BuildSignatureScriptBase + 138, q, m⟩ (fun t =>
      t.pc = coreRV64BuildSignatureScriptBase + 160 ∧ BuilderBase r t.regs ∧
      t.regs 15 = ptr ∧ t.regs 8 = dst ∧ t.regs 13 = dst + word n ∧
      t.mem = payloadCount m (width + n)) := by
  have obj := regs.1.2.1
  have first := regs.2.1
  have len := regs.2.2.1
  have low := regs.2.2.2.1
  have last := regs.2.2.2.2
  have eq : word width + word n = word (width + n) := (BitVec.ofNat_add _ _).symm
  have sum := Tokenizer.extend_small (by omega : width + n < 2 ^ 31)
  rv_window mapped ex
  rw [obj, old]
  refine ⟨access (by decide), ?_⟩
  rv_stores mapped ex as after with [first, len, low, last, cursor]
  simp only [Tokenizer.extend_small (by omega : width < 2 ^ 31), eq, sum,
    first, last, beq_iff_eq, payloadDistinct ptr pos bound, ↓reduceIte]
  refine ⟨_, .refl, rfl, ⟨regs.1.1, obj, regs.1.2.2.1, ?_⟩, rfl, cursor, rfl, rfl⟩
  intro j hj
  have same := regs.1.2.2.2 j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact same

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
