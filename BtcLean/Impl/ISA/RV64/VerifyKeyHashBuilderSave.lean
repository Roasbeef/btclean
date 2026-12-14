import BtcLean.Impl.ISA.RV64.VerifyKeyHashBuilderReach

/-!
  # The RV64 signature push builder prologue

  The vector length comes from the two pointers in the received header.
  The original script is still adjacent to the builder destination.

  Checked claims:
  * The 75-byte branch depends on the original length including the hash byte.
  * The save area preserves all reads outside its 128-byte frame.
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

/-- The signature builder reserves a separate 128-byte frame. -/
def builderFrame : Word := checkFrame + -128

/-- The script builder saves the caller registers and a local stack guard. -/
def BuilderSaved (r : Nat → Word) (m : Memory) : Prop :=
  readLE m (builderFrame + 120) 8 = r 1 ∧
  readLE m (builderFrame + 112) 8 = r 8 ∧
  readLE m (builderFrame + 104) 8 = r 9 ∧
  readLE m (builderFrame + 96) 8 = r 18 ∧
  readLE m (builderFrame + 88) 8 = r 19 ∧
  readLE m (builderFrame + 80) 8 = r 20 ∧
  readLE m (builderFrame + 72) 8 = r 21 ∧
  readLE m (builderFrame + 64) 8 = r 22 ∧
  readLE m (builderFrame + 56) 8 = r 23 ∧
  readLE m (builderFrame + 40) 8 = 0xc0ffee

/-- The private save area after the script builder has read its guard. -/
def builderSave (m : Memory) (r : Nat → Word) : Memory :=
  let m := store64 m (builderFrame + 72) (r 21)
  let m := store64 m (builderFrame + 40) 0xc0ffee
  let m := store64 m (builderFrame + 112) (r 8)
  let m := store64 m (builderFrame + 96) (r 18)
  let m := store64 m (builderFrame + 120) (r 1)
  let m := store64 m (builderFrame + 104) (r 9)
  let m := store64 m (builderFrame + 88) (r 19)
  let m := store64 m (builderFrame + 80) (r 20)
  let m := store64 m (builderFrame + 64) (r 22)
  let m := store64 m (builderFrame + 56) (r 23)
  m

/-- All incoming words and the stack guard can be read back from the save area. -/
theorem builderSave_words (m : Memory) (r : Nat → Word) :
    BuilderSaved r (builderSave m r) := by
  simp (disch := decide) only [BuilderSaved, builderSave, store64, DisjointRead.read_field,
    Scan.read_eight, true_and]

/-- The save area changes only the 128-byte helper frame. -/
theorem builderSave_frame (m : Memory) (r : Nat → Word) :
    Framed m (builderSave m r) builderFrame 128 := by
  unfold builderSave
  iterate 10
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The builder keeps the signature vector in s0, the output in s2 and the
guard pointer in s5. The high saved registers have not been touched. -/
def BuildLive (r : Nat → Word) (array : Word) (a : Nat → Word) : Prop :=
  a 2 = builderFrame ∧ a 8 = array ∧ a 18 = checkFrame + 88 ∧ a 21 = 0x6028 ∧
  ∀ j, j ∈ [3, 4, 24, 25, 26, 27] → a j = r j

/-- The first size test selects direct pushes through 75 bytes. -/
def markPC (n : Nat) : Word :=
  if 75 < n then coreRV64BuildSignatureScriptBase + 214 else coreRV64BuildSignatureScriptBase + 56

set_option maxHeartbeats 2000000 in
-- Check both header reads, the guard loads and ten stores to the builder frame.
/-- The builder reads the original signature vector and branches at 75 bytes.
Its destination is still empty and every write stays inside its own frame. -/
theorem saveBuilder {n : Nat}
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (top : r 2 = checkFrame) (dst : r 10 = checkFrame + 88) (src : r 11 = array)
    (start : readLE m array 8 = ptr) (stop : readLE m (array + 8) 8 = ptr + word n)
    (first : DataAccess permissions.readable array 8)
    (last : DataAccess permissions.readable (array + 8) 8)
    (empty : BlankPush m) (size : n ≤ 520)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64BuildSignatureScriptBase, r, m⟩ (fun t =>
      t.pc = markPC n ∧ BuildLive r array t.regs ∧ t.regs 10 = checkFrame + 88 ∧
      t.regs 14 = 0 ∧ t.regs 15 = word n ∧ BuilderSaved r t.mem ∧
      Framed m t.mem builderFrame 128) := by
  rv_window mapped ex
  rw [src, start]
  erw [stop]
  refine ⟨first, last, ?_⟩
  rv_stores mapped ex as initial with [top]
  refine ⟨access (by decide), ?_⟩
  change readLE m (coreRV64BuildSignatureScriptBase + 9643156#64) 8 = 0x6028 at cell
  have separate : DisjointRead (checkFrame + (-128 + 72)) 8
      (coreRV64BuildSignatureScriptBase + 9643156#64) 8 := away (by decide)
  rw [separate.read_store, cell]
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, guard]
  rv_stores initial ex as written with [top, dst]
  rw [dst]
  refine ⟨access (by decide), ?_⟩
  have length : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have zero : readLE m (checkFrame + 88 + 28) 4 = 0 := empty.2.2.2.2
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, zero,
    BitVec.add_comm ptr, BitVec.add_sub_cancel, length]
  refine ⟨_, .refl, ?_, ⟨rfl, src, rfl, rfl, ?_⟩, dst, rfl, rfl, ?_, ?_⟩
  · simp [markPC]
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact builderSave_words m r
  · exact builderSave_frame m r

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
