import BtcLean.Impl.ISA.RV64.VerifyKeyHashBound

/-!
  # The RV64 EvalChecksig prologue

  The result and error addresses arrive on the caller's stack. The
  helper must read both before invoking its legacy signature path.

  Checked claims:
  * The checked prologue retains all saved registers and both vectors.
  * The signature version selects the base path and all writes stay in the frame.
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

/-- EvalChecksig uses a 240-byte private activation below EvalScript. -/
def checkFrame : Word := child sp + -240

/-- The frame holds the link, all twelve nonvolatile registers and the canary. -/
def CheckSaved (r : Nat → Word) (m : Memory) : Prop :=
  readLE m (checkFrame + 232) 8 = r 1 ∧
  readLE m (checkFrame + 224) 8 = r 8 ∧
  readLE m (checkFrame + 216) 8 = r 9 ∧
  readLE m (checkFrame + 208) 8 = r 18 ∧
  readLE m (checkFrame + 200) 8 = r 19 ∧
  readLE m (checkFrame + 192) 8 = r 20 ∧
  readLE m (checkFrame + 184) 8 = r 21 ∧
  readLE m (checkFrame + 176) 8 = r 22 ∧
  readLE m (checkFrame + 168) 8 = r 23 ∧
  readLE m (checkFrame + 160) 8 = r 24 ∧
  readLE m (checkFrame + 152) 8 = r 25 ∧
  readLE m (checkFrame + 144) 8 = r 26 ∧
  readLE m (checkFrame + 136) 8 = r 27 ∧
  readLE m (checkFrame + 120) 8 = 0xc0ffee

/-- The base branch retains the vector arguments, flags, checker,
status pointer, result pointer and the guard cell across the helper body. -/
def CheckLive (array : Word) (r : Nat → Word) (bits : Word := 0) : Prop :=
  r 2 = checkFrame ∧ r 8 = 0 ∧ r 9 = bits ∧ r 18 = array ∧ r 19 = array + 24 ∧
  r 20 = 0x6028 ∧ r 21 = 0x4000 ∧ r 22 = child sp + 202 ∧ r 23 = 0x4800

/-- The save area contains the incoming registers, return address and stack guard. -/
def checkSave (m : Memory) (r : Nat → Word) : Memory :=
  let m := store64 m (checkFrame + 192) (r 20)
  let m := store64 m (checkFrame + 224) (r 8)
  let m := store64 m (checkFrame + 120) 0xc0ffee
  let m := store64 m (checkFrame + 216) (r 9)
  let m := store64 m (checkFrame + 208) (r 18)
  let m := store64 m (checkFrame + 200) (r 19)
  let m := store64 m (checkFrame + 184) (r 21)
  let m := store64 m (checkFrame + 176) (r 22)
  let m := store64 m (checkFrame + 168) (r 23)
  let m := store64 m (checkFrame + 232) (r 1)
  let m := store64 m (checkFrame + 160) (r 24)
  let m := store64 m (checkFrame + 152) (r 25)
  let m := store64 m (checkFrame + 144) (r 26)
  let m := store64 m (checkFrame + 136) (r 27)
  m

/-- Reading the saved frame recovers every original word. -/
theorem checkSave_words (m : Memory) (r : Nat → Word) :
    CheckSaved r (checkSave m r) := by
  simp (disch := decide) only [CheckSaved, checkSave, store64, DisjointRead.read_field,
    Scan.read_eight, true_and]

/-- All writes in the save area are local to the 240-byte helper frame. -/
theorem checkSave_frame (m : Memory) (r : Nat → Word) :
    Framed m (checkSave m r) checkFrame 240 := by
  unfold checkSave
  iterate 14
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The helper's arguments at entry, for a script code of n bytes. -/
def CheckArgs (array bits : Word) (n : Nat) (t : State) : Prop :=
  t.pc = coreRV64EvalCheckSigBase ∧ t.regs 2 = child sp ∧
  t.regs 10 = array ∧ t.regs 11 = array + 24 ∧
  t.regs 12 = 0x10000 ∧ t.regs 13 = 0x10000 + word n ∧
  t.regs 15 = bits ∧ t.regs 16 = 0x4800 ∧ t.regs 17 = 0 ∧
  readLE t.mem (child sp) 8 = 0x4000 ∧ readLE t.mem (child sp + 8) 8 = child sp + 202

/-- The interpreter's P2PKH call has these arguments at length 25. -/
theorem checkArgs {old : Memory} {version bits : Word} {t : State}
    (entry : SigArgs old array version t) (ctx : SigContext t bits) :
    CheckArgs array bits 25 t := by
  obtain ⟨pc, _, top, _, ⟨sig, pub, _⟩, _, _, status, result, _⟩ := entry
  obtain ⟨start, stop, _, flags, checker, base⟩ := ctx
  rw [top] at status result
  exact ⟨pc, top, sig, pub, start, stop, flags, checker, base, status, result⟩

set_option maxHeartbeats 2200000 in
-- Check fourteen decoded stores and recover the two stacked arguments.
/-- The pinned helper creates its private frame, reads both stacked arguments
and takes the base-version branch with the entire script code. -/
theorem saveCheck {bits : Word} {n : Nat}
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (entry : CheckArgs array bits n ⟨coreRV64EvalCheckSigBase, r, m⟩)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase, r, m⟩ (fun u =>
      u.pc = coreRV64EvalCheckSigBase + 278 ∧ CheckLive array u.regs bits ∧
      u.regs 12 = 0x10000 ∧ u.regs 13 = 0x10000 + word n ∧ u.regs 3 = r 3 ∧ u.regs 4 = r 4 ∧
      CheckSaved r u.mem ∧ Framed m u.mem checkFrame 240) := by
  obtain ⟨_, top, sig, pub, start, stop, flags, checker, base, status, result⟩ := entry
  dsimp only at top sig pub status result start stop flags checker base
  rv_window mapped ex
  rv_stores mapped ex as first with [top]
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store]
  change readLE m (coreRV64EvalCheckSigBase + (7061508#64 + -172)) 8 = 0x6028 at cell
  rw [cell]
  rv_stores first ex as second with []
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, guard]
  rv_stores second ex as current with []
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [base, ite_eq_right (by decide)]
  rv_window current ex
  change readLE m (child sp + (-240 + 240)) 8 = 0x4000 at status
  change readLE m (child sp + (-240 + 248)) 8 = child sp + 202 at result
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, status, result]
  refine ⟨_, .refl, rfl, ⟨rfl, rfl, flags, sig, pub, rfl, rfl, rfl, checker⟩,
    start, stop, rfl, rfl, ?_, ?_⟩
  · exact checkSave_words m r
  · exact checkSave_frame m r

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
