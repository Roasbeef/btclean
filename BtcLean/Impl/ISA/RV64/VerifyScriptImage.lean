import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualImage

/-!
  # Static memory for any locking script on RV64 Core

  The linked image and the caller's objects do not depend on the locking
  script except for its bytes and length. State the facts read by the
  signature helper for every script within the interpreter's size limit.

  Checked claims:
  * ScriptImage.mapped recovers every linked function and table.
  * ScriptImage.program recovers the exact bytes of the locking script.
  * The malloc, memcpy and free stubs reach their resolved services.
  * ImageAt is the instance for a P2PKH locking script.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access imageIndex executable ordered)
open Tokenizer (word Keeps)
open EngineWitness (Segment)
open Scan (Framed)

set_option maxRecDepth 65536

variable {script hash : List UInt8} {m heap : Memory} {s t : State}
/-- The library entry is reached with all registers intact except the
architectural link and target scratch registers used by the PLT. -/
def AtGrowthStub (target : Word) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = target ∧ t.mem = m ∧ ∀ j, j ≠ 6 → j ≠ 28 → t.regs j = r j

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The complete locking script remains at its original address. -/
theorem ScriptImage.program (h : ScriptImage script m) (small : script.length ≤ 10000) :
    Core.ScriptRange m 0x10000 (0x10000 + word script.length) script := by
  have view := Core.SequenceScript.scriptWith (fallback := supplied.bytes) (base := 0x10000)
    (i := imageIndex 0x10000) (ordered small) rfl small (by decide)
  have base : (0x10000 : Word).toNat = 0x10000 := rfl
  have span : Span staticByte 0x10000 script.length := staticSpan (by omega)
  exact view.after fun i hi => h _ (span.2 i (by omega))

/-- The linked malloc stub loads its own resolved slot and jumps
to the service with all call arguments intact. -/
theorem ScriptImage.malloc (h : ScriptImage script m) (small : script.length ≤ 10000)
    (r : Nat → Word) :
    CheckedArrives permissions ⟨coreRV64MallocPLTBase, r, m⟩ (AtGrowthStub 0x5500 r m) := by
  have code := h.mapped small (imageIndex coreRV64MallocPLTBase) rfl (by decide)
  have ex := executable .malloc (by decide)
  have slot : readLE m coreRV64MallocSlot 8 = 0x5500 := h.field small rfl (by decide)
  rw [← BitVec.add_zero coreRV64MallocPLTBase]
  rv_window code ex
  refine ⟨access (by decide), ?_⟩
  erw [slot]
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  intro j a b
  simp [put_apply, a, b]

/-- The linked memcpy stub reaches its service in the same way. -/
theorem ScriptImage.memcpy (h : ScriptImage script m) (small : script.length ≤ 10000)
    (r : Nat → Word) :
    CheckedArrives permissions ⟨coreRV64MemcpyPLTBase, r, m⟩ (AtGrowthStub 0x5700 r m) := by
  have code := h.mapped small (imageIndex coreRV64MemcpyPLTBase) rfl (by decide)
  have ex := executable .memcpy (by decide)
  have slot : readLE m coreRV64MemcpySlot 8 = 0x5700 := h.field small rfl (by decide)
  rw [← BitVec.add_zero coreRV64MemcpyPLTBase]
  rv_window code ex
  refine ⟨access (by decide), ?_⟩
  erw [slot]
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  intro j a b
  simp [put_apply, a, b]

/-- The linked free stub reaches its service in the same way. -/
theorem ScriptImage.free (h : ScriptImage script m) (small : script.length ≤ 10000)
    (r : Nat → Word) :
    CheckedArrives permissions ⟨coreRV64FreePLTBase, r, m⟩ (AtGrowthStub 0x5600 r m) := by
  have code := h.mapped small (imageIndex coreRV64FreePLTBase) rfl (by decide)
  have ex := executable .free (by decide)
  have slot : readLE m coreRV64FreeSlot 8 = 0x5600 := h.field small rfl (by decide)
  rw [← BitVec.add_zero coreRV64FreePLTBase]
  rv_window code ex
  refine ⟨access (by decide), ?_⟩
  erw [slot]
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  intro j a b
  simp [put_apply, a, b]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
