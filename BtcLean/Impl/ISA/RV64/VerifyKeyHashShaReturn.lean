import BtcLean.Impl.ISA.RV64.VerifyKeyHashShaInit

/-!
  # RV64 Core returns from the SHA-256 constructor

  The final two stores save the actual link and reset the byte
  count. The guard load selects the ordinary return block.

  Checked claims:
  * The linked code reaches the saved return address, restores
    the stack pointer and preserves the callee-saved registers.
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

/-- The constructor saves the link below the interpreter frame
and records zero input bytes in the receiver. -/
def finishSha (m : Memory) (link : Word) : Memory :=
  store64 (store64 m (child sp + -8) link) (child sp + 1448) 0

/-- The last constructor stores save the return link and clear the byte count. -/
def shaClose (m : Memory) (base ctx link : Word) : Memory :=
  store64 (store64 m (base + 24) link) (ctx + 96) 0

/-- With the guard intact and disjoint stack and receiver fields,
the constructor returns to its caller and clears the byte count. -/
theorem shaReturnAt {base ctx : Word}
    (mapped : Text.Mapped coreRV64Sha256CtorBase coreRV64Sha256Ctor m)
    (ex : TextAccess permissions coreRV64Sha256CtorBase coreRV64Sha256Ctor.size)
    (top : r 2 = base) (receiver : r 10 = ctx) (ptr : r 14 = 0x6028)
    (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m (base + 8) 8 = readLE m 0x6028 8)
    (save : DataAccess permissions.writable (base + 24) 8)
    (count : DataAccess permissions.writable (ctx + 96) 8)
    (check : DataAccess permissions.readable (base + 8) 8)
    (reload : DataAccess permissions.readable (base + 24) 8)
    (localGuard : DisjointRead (ctx + 96) 8 (base + 8) 8)
    (localLink : DisjointRead (ctx + 96) 8 (base + 24) 8)
    (cellLink : DisjointRead (base + 24) 8 0x6028 8)
    (cellCount : DisjointRead (ctx + 96) 8 0x6028 8) :
    CheckedArrives permissions ⟨coreRV64Sha256CtorBase + 96, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = base + 32 ∧
      (∀ j, j ∉ [1, 2, 13, 15] → t.regs j = r j) ∧
      t.mem = shaClose m base ctx (r 1)) := by
  rv_window mapped ex
  rw [top]
  refine resumeStore ex save mapped ?_
  intro spill
  rv_window spill ex
  rw [receiver]
  refine resumeStore ex count spill ?_
  intro cleared
  rv_window cleared ex
  rw [top, ptr]
  refine ⟨check, access (by decide), ?_⟩
  rw [localGuard.read_store, DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
    cellCount.read_store, cellLink.read_store, guard, ite_eq_right (by simp)]
  rv_window cleared ex
  rw [top]
  refine ⟨reload, ?_⟩
  rw [localLink.read_store, Scan.read_eight, even]
  refine ⟨_, .refl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right, ite_true]

/-- The constructor clears the byte count, checks the guard
against the saved copy and returns through the reloaded link. -/
theorem shaReturn (mapped : Text.Mapped coreRV64Sha256CtorBase coreRV64Sha256Ctor m)
    (ex : TextAccess permissions coreRV64Sha256CtorBase coreRV64Sha256Ctor.size)
    (top : r 2 = child sp + -32) (receiver : r 10 = child sp + 1352)
    (ptr : r 14 = 0x6028) (link : r 1 = coreRV64EvalScriptBase + 13000)
    (guard : readLE m (child sp + -24) 8 = readLE m 0x6028 8) :
    CheckedArrives permissions ⟨coreRV64Sha256CtorBase + 96, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 13000 ∧ t.regs 2 = child sp ∧
      (∀ j, j ∉ [1, 2, 13, 15] → t.regs j = r j) ∧ t.mem = finishSha m (r 1)) := by
  have even : r 1 &&& ~~~1 = r 1 := by rw [link]; decide
  have result := shaReturnAt mapped ex top receiver ptr even guard
    ⟨by decide, writable (by decide) (by decide)⟩
    ⟨by decide, writable (by decide) (by decide)⟩ (access (by decide)) (access (by decide))
    (away (by decide)) (away (by decide)) (away (by decide)) (away (by decide))
  obtain ⟨out, path, pc, stack, kept, memory⟩ := result
  exact ⟨out, path, pc.trans link, stack, kept, memory⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
