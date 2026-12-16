import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureMemory

/-!
  # Core's script arguments on RV64

  The prevector points into the same immutable locking script
  for the template checks and each GetScriptOp call. No witness
  bytes are needed when all verification flags are clear.

  Checked claims:
  * The reader can access exactly the encoded locking bytes.
  * The two template checks receive the original object.
  * The interpreter sees the initialized guards and canary.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequenceFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (interval separate Segment)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond fills atDelete)
open Tokenizer (word)

set_option maxRecDepth 16384

variable {bytes : List UInt8} (small : bytes.length ≤ 10000)

include small

variable [supplied : Core.CallerMemory (BitVec 64)]

private theorem warmByte {a : Word} (i : Nat) (idx : (parts bytes)[i]? = some (.image a #[1]))
    (ok : 0x8000 ≤ a.toNat ∧ a.toNat + 1 ≤ 0x1000000) :
    Eval.Initialized permissions (memory bytes) (child sp) a := by
  have h : (child sp).toNat = 0x7660 := by decide
  exact ⟨⟨Nat.mod_one _, readable ok.2⟩, away (by omega), initialized small i idx⟩

/-- The static guard checks and guard-acquisition helper are mapped
at the interpreter's bias. All four static guards are initialized. -/
theorem warm : Eval.Warm permissions (memory bytes) coreRV64EvalScriptBase (child sp) :=
  ⟨Segment.mappedWith (i := imageIndex coreRV64EvalScriptBase) (ordered small) rfl,
    executable .eval (by decide +kernel),
    away (by decide +kernel),
    Segment.mappedWith (i := imageIndex coreRV64GuardAcquireBase) (ordered small) rfl,
    executable .guard (by decide +kernel), away (by decide +kernel),
    warmByte small (imageIndex coreRV64ZeroGuard) rfl (by decide),
    warmByte small (imageIndex coreRV64OneGuard) rfl (by decide),
    warmByte small (imageIndex coreRV64FalseGuard) rfl (by decide),
    warmByte small (imageIndex coreRV64TrueGuard) rfl (by decide)⟩

/-- The caller supplies aligned access to the canary and the nonnull
status word, separate from both frames and all code and static guards. -/
theorem environment :
    Environment permissions (memory bytes) coreRV64EvalScriptBase sp (regs 15) 0x6028 0xc0ffee := by
  refine ⟨warm small, outside (by decide +kernel), outside (by decide +kernel), ?_,
    ⟨access (by decide), cell small, outside (by decide)⟩,
    ⟨access (by decide), canary small, outside (by decide)⟩,
    fun _ => ⟨⟨by decide, interval (by decide) ?_⟩, away (by decide), away (by decide)⟩⟩
  · intro off mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact outside (by decide)
  · intro x lo hi
    exact .inl ⟨lo, hi⟩

/-- The unlocking prevector has a readable zero length in inline storage. -/
theorem unlocking : EmptyScript permissions (memory bytes) sp (regs 15) (regs 10) :=
  ⟨⟨access (by decide), away (by decide),
    .inl (SequenceScript.readSizeWith (i := 0) (n := 0) (ordered small) rfl (by decide))⟩,
    outside (by decide)⟩

omit supplied in
omit small in
private theorem clear {a : Word} {n : Nat}
    (ok : a.toNat + n ≤ 2 ^ 64 ∧ (a.toNat + n ≤ 0x7000 ∨ 0x8000 ≤ a.toNat)) :
    (Eval.slots (child sp)).Clear 112 a n := by
  have t : (child sp).toNat = 0x7660 := by decide
  unfold Eval.slots
  exact ⟨away (by dsimp; omega), away (by dsimp; omega), away (by dsimp; omega)⟩

/-- GetScriptOp can read the entire locking script and write its
private frame without overlapping the canary or script. -/
theorem reader : Eval.Reader permissions (memory bytes) coreRV64EvalScriptBase (child sp)
    0x6028 0x10000 bytes.length := by
  refine ⟨Segment.mappedWith (i := imageIndex coreRV64GetOpBase) (ordered small) rfl,
    executable .reader (by decide +kernel),
    clear (by decide +kernel), clear ?_, access (by decide), readable (by decide),
    writable (by decide) (by decide), ⟨access (by decide), cell small, away (by decide)⟩,
    ⟨access (by decide), clear (by decide)⟩⟩
  rw [show (0x10000 : Word).toNat = 0x10000 by decide]
  omega

/-- The pointer, biased length and contents describe precisely the
script selected by the caller. -/
theorem locking : Locking permissions (memory bytes) coreRV64EvalScriptBase sp (regs 15)
    0x6028 (regs 11) 0x10000 (0x10000 + word bytes.length) bytes := by
  have ok := ordered small
  refine ⟨.inr ⟨SequenceScript.readSizeWith (i := 3) ok rfl (by omega),
    Segment.readFieldWith (i := 1) ok rfl⟩,
    SequenceScript.scriptWith (i := imageIndex 0x10000) ok rfl small (by decide),
    access (by decide), access (by decide), outside (by decide), outside ?_,
    reader small, outside (by decide +kernel)⟩
  rw [show (0x10000 : Word).toNat = 0x10000 by decide]
  omega

/-- No witness bytes are inspected with the witness bit clear.
Both predicates and sized delete retain their original images. -/
theorem suffix (witness : List (List UInt8)) :
    Suffix permissions live live (memory bytes) 0 sp low 0x6028 regs .none witness :=
  ⟨fun _ h => h, kept (by decide +kernel),
    text small .hash (imageIndex coreRV64IsPayToScriptHashBase) rfl (by decide +kernel),
    text small .witness (imageIndex coreRV64IsWitnessProgramBase) rfl (by decide +kernel),
    text small .delete (imageIndex coreRV64SizedDeleteBase) rfl (by decide +kernel),
    ⟨kept (by decide), away (by decide), outside (by decide)⟩,
    ⟨kept (by decide), away (by decide), outside (by decide)⟩,
    fun h => False.elim (by revert h; decide), (fun h => by cases h),
    ⟨kept (by decide), away (by decide)⟩, ⟨kept (by decide), fun _ => kept (by decide)⟩,
    kept (by decide), by decide, by decide, (fun h => by cases h), by decide⟩

end BtcLean.Impl.ISA.RV64.VerifySequenceFixture
