import BtcLean.Impl.ISA.RV64.VerifyKeyHashStatic

/-!
  # The linked RV64 Core loop image

  Use a single fact about static bytes to recover the script
  object, suffix and the code and data for the next dispatch.

  Checked claims:
  * The interpreter, reader and dispatch table are the loaded images.
  * The script ends with the selected pair of opcodes at bytes 23 and 24.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (imageIndex readable writable access)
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

open VerifySequenceFixture (ordered executable)
open EngineWitness (Segment)
open Tokenizer (Keeps)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The initial segment table determines the current bytes of
any code or constant array in the static address range. -/
theorem ImageAt.mapped {base : Word} {code : Array (BitVec 8)}
    (h : ImageAt hash m) (size : hash.length = 20) (i : Nat)
    (entry : (VerifySequenceFixture.parts (118 :: 169 :: 20 :: (hash ++ [136, 172])))[i]? =
      some (.image base code))
    (loc : 0x8000 ≤ base.toNat ∧ base.toNat + code.size ≤ 0x1000000) :
    Text.Mapped base code m := by
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172])).length ≤ 10000 := by simp [size]
  exact Keeps.mapped h (staticSpan (by omega)) (Segment.mappedWith (ordered small) entry)

/-- The pinned interpreter remains loaded and executable. -/
theorem ImageAt.interpreter (h : ImageAt hash m) (size : hash.length = 20) :
    Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m ∧
    TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size :=
  ⟨h.mapped size (imageIndex coreRV64EvalScriptBase) rfl (by decide +kernel),
    executable .eval (by decide +kernel)⟩

/-- The caller's indirect branch reads the complete linked table. -/
theorem ImageAt.table (h : ImageAt hash m) (size : hash.length = 20) :
    Text.Mapped coreRV64EvalDispatchBase coreRV64EvalDispatch m :=
  h.mapped size (imageIndex coreRV64EvalDispatchBase) rfl (by decide +kernel)

/-- The locking prevector still points to the selected script.
Its end and the guard indirection are unchanged. -/
theorem ImageAt.header (h : ImageAt hash m) (size : hash.length = 20) :
    Core.EndAt m 0x3000 (0x10000 + 25) ∧
      readLE m (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028 := by
  let pk := 118 :: 169 :: 20 :: (hash ++ [136, 172])
  have length : pk.length = 25 := by simp [pk, size]
  have small : pk.length ≤ 10000 := by omega
  have lay := ordered small
  refine ⟨⟨0x10000, pk.length, .inr ⟨?_, ?_⟩, by omega, by rw [length]; rfl⟩, ?_⟩
  · rw [Keeps.read h (staticSpan (by decide))]
    exact Core.SequenceScript.readSizeWith (i := 3) lay rfl (by omega)
  · rw [Keeps.read h (staticSpan (by decide))]
    exact Segment.readFieldWith (i := 1) lay rfl
  rw [Keeps.read h (staticSpan (by decide))]
  exact VerifySequenceFixture.cell small

/-- The final two opcodes in memory are EQUALVERIFY and CHECKSIG,
irrespective of the preceding twenty bytes. -/
theorem ImageAt.suffix (h : ImageAt hash m) (size : hash.length = 20) :
    Core.ScriptRange m (0x10000 + 23) (0x10000 + 25) [136, 172] := by
  let pk := 118 :: 169 :: 20 :: (hash ++ [136, 172])
  have length : pk.length = 25 := by simp [pk, size]
  have small : pk.length ≤ 10000 := by omega
  have view := Core.SequenceScript.scriptWith (fallback := supplied.bytes) (base := 0x10000)
    (i := imageIndex 0x10000) (ordered small) rfl small (by decide)
  have rest := view.drop (k := 23) (by omega)
  have endAt : pk.drop 23 = [136, 172] := by
    change (hash ++ [136, 172]).drop 20 = _
    rw [← size, List.drop_left]
  rw [length, endAt] at rest
  have span : Span staticByte (0x10000 + 23) 2 := staticSpan (by decide)
  exact rest.after fun i hi => h _ (span.2 i hi)

/-- The reached reader can consume the remaining nonempty suffix
without aliasing either of its frames or the guard. -/
theorem ImageAt.reader {data : Word} {len : Nat}
    (h : ImageAt hash m) (size : hash.length = 20)
    (bound : 0x10000 ≤ data.toNat ∧ data.toNat + len ≤ 0x10000 + 25) :
    Eval.Reader permissions m coreRV64EvalScriptBase (child sp) 0x6028 data len := by
  have apart {p : Word} {n : Nat} (fit : p.toNat + n ≤ 0x8000) :
      DisjointRead p n data len := away (by omega)
  refine ⟨h.mapped size (imageIndex coreRV64GetOpBase) rfl (by decide +kernel),
    executable .reader (by decide +kernel),
    Eval.clearSlots (away (by decide +kernel)) (away (by decide +kernel)),
    Eval.clearSlots (apart (by decide)) (apart (by decide)),
    access ⟨Nat.mod_one _, by omega⟩, readable (by decide), writable (by decide) (by decide),
    ⟨access (by decide), (h.header size).2, away (by decide)⟩,
    ⟨access (by decide), Eval.clearSlots (away (by decide)) (away (by decide))⟩⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
