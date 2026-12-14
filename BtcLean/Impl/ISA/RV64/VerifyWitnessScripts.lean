import BtcLean.Impl.ISA.RV64.VerifyWitnessMemory

/-!
  # The Core RV64 interpreter entry and scripts

  Both script prevectors are inline. The verifier passes the empty
  unlocking script and the one-byte locking script to the linked
  interpreter, which uses a nested reader and an initialized guard.

  Checked claims:
  * The linked interpreter has the initialized statics, canary
    and writable status slot required by VerifyScript.
  * The inline scripts represent an empty scriptSig and OP_1.
  * The linked GetOp reader can access the complete locking script
    and has a private frame disjoint from the script and code.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.EngineWitness (interval separate)
open BtcLean.Impl.ISA.RV64.Verify
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 16384

private theorem warmByte {a : Word} (i : Nat) (idx : parts[i]? = some (.image a #[1]))
    (ok : 0x8000 ≤ a.toNat ∧ a.toNat + 1 ≤ 0xe00000) :
    Eval.Initialized permissions memory (child sp) a := by
  have h : (child sp).toNat = 0x7660 := by decide
  exact ⟨⟨Nat.mod_one _, readable ok.2⟩, away (by omega), initialized i idx⟩

/-- The static guard checks and guard-acquisition helper are mapped
at the interpreter's bias. All four static guards are initialized. -/
theorem warm : Eval.Warm permissions memory coreRV64EvalScriptBase (child sp) :=
  ⟨Segment.mapped (i := 11) ordered rfl, executable (by decide +kernel),
    away (by decide +kernel), Segment.mapped (i := 17) ordered rfl,
    executable (by decide +kernel), away (by decide +kernel), warmByte 25 rfl (by decide),
    warmByte 26 rfl (by decide), warmByte 27 rfl (by decide), warmByte 28 rfl (by decide)⟩

/-- The caller supplies aligned access to the canary and the nonnull
status word, separate from both frames and all code and static guards. -/
theorem environment :
    Environment permissions memory coreRV64EvalScriptBase sp (regs 15) 0x6028 0xc0ffee := by
  refine ⟨warm, outside (by decide +kernel), outside (by decide +kernel), ?_,
    ⟨access (by decide), cell, outside (by decide)⟩,
    ⟨access (by decide), canary, outside (by decide)⟩,
    fun _ => ⟨⟨by decide, interval (by decide) ?_⟩, away (by decide), away (by decide)⟩⟩
  · intro off mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact outside (by decide)
  · intro x lo hi
    exact .inl ⟨lo, hi⟩

/-- The unlocking prevector has a readable zero length in inline storage. -/
theorem unlocking : EmptyScript permissions memory sp (regs 15) (regs 10) :=
  ⟨⟨access (by decide), away (by decide), .inl (by decide +kernel)⟩, outside (by decide)⟩

private theorem clear {a : Word} {n : Nat}
    (ok : a.toNat + n ≤ 2 ^ 64 ∧ (a.toNat + n ≤ 0x7000 ∨ 0x8000 ≤ a.toNat)) :
    (Eval.slots (child sp)).Clear 112 a n := by
  have t : (child sp).toNat = 0x7660 := by decide
  unfold Eval.slots
  exact ⟨away (by dsimp; omega), away (by dsimp; omega), away (by dsimp; omega)⟩

/-- The reader, its writable frame and the byte at the inline cursor
are available under the same permissions as the interpreter. -/
theorem reader : Eval.Reader permissions memory coreRV64EvalScriptBase (child sp)
    0x6028 (regs 11) 1 :=
  ⟨Segment.mapped (i := 14) ordered rfl, executable (by decide +kernel),
    clear (by decide +kernel), clear (by decide), access (by decide), readable (by decide),
    writable (by decide) (by decide), ⟨access (by decide), cell, away (by decide)⟩,
    ⟨access (by decide), clear (by decide)⟩⟩

/-- The locking prevector contains exactly one OP_1 at the inline
data pointer. The first reader call can consume this byte. -/
theorem locking : Locking permissions memory coreRV64EvalScriptBase sp (regs 15)
    0x6028 (regs 11) (regs 11) 0x3001 [81] := by
  refine ⟨.inl ⟨by decide +kernel, by decide, rfl⟩, ⟨by decide, by decide, ?_⟩,
    access (by decide), access (by decide), outside (by decide), outside (by decide),
    reader, outside (by decide +kernel)⟩
  intro i hi
  have : i = 0 := by simpa using hi
  subst i
  exact Segment.mapped (i := 1) (base := 0x3000) (code := #[81]) ordered rfl 0 (by decide)

end BtcLean.Impl.ISA.RV64.VerifyWitness
