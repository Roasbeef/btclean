import BtcLean.Impl.ISA.RV64.VerifyKeyHashShaMemory

/-!
  # The checked RV64 Core SHA-256 constructor return

  The caller established the loaded constructor, the exact
  receiver and link, and the source of the canary. The return
  below follows from the linked constructor instructions.

  Checked claims:
  * The constructor returns to the interpreter with its context
    initialized and the loop registers and key slot intact.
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

/-- The returned machine state contains the initial SHA-256
context and preserves the caller's key address and code. -/
def Initialized (v w : State) : Prop :=
  CheckedTrace permissions v w ∧ w.pc = coreRV64EvalScriptBase + 13000 ∧
    w.regs 2 = child sp ∧ w.regs 8 = receiver ∧ w.regs 20 = v.regs 20 ∧
    (∀ j, j ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] →
      w.regs j = v.regs j) ∧
    w.mem = constructed v.mem ∧ Core.Sha.Initial w.mem receiver ∧
    Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript w.mem ∧ HashText w.mem

/-- The actual constructor guard test succeeds, and the checked
return reaches the caller with a zero count and all eight IV words. -/
theorem AtCtor.initialize {u v : State} (entry : AtCtor u v)
    (cell : readLE v.mem 0xd04a98 8 = 0x6028) (value : readLE v.mem 0x6028 8 = 0xc0ffee)
    (exec : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size) :
    ∃ w, Initialized v w := by
  obtain ⟨_, pc, link, top, ctx, saved, _, _, _, _, _, _, image, helpers⟩ := entry
  obtain ⟨code, ex, _⟩ := helpers.sha256Ctor
  obtain ⟨a, start, first, stack, ptr, ra, dst, same, memory⟩ :=
    shaPrologue (r := v.regs) code ex top cell value
  rw [← pc] at start
  obtain ⟨b, body, second, keep, written⟩ :=
    shaStores (start.mapped code ex.2) ex (dst.trans ctx)
  rw [← first] at body
  rw [memory, dst, ctx] at written
  have guard : readLE b.mem (child sp + -24) 8 = readLE b.mem 0x6028 8 := by
    rw [written]
    exact entered_guard value
  obtain ⟨w, done, resume, spEq, held, finish⟩ :=
    shaReturn (body.mapped (start.mapped code ex.2) ex.2) ex
      ((keep 2 (by decide)).trans stack) ((keep 10 (by decide)).trans (dst.trans ctx))
      ((keep 14 (by decide)).trans ptr) ((keep 1 (by decide)).trans (ra.trans link)) guard
  rw [← second] at done
  have run : CheckedTrace permissions v w := start.trans (body.trans done)
  have equal (j : Nat) (hj : j ∉ [1, 2, 13, 14, 15]) : w.regs j = v.regs j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    refine (held j ?_).trans ((keep j (by omega)).trans (same j ?_))
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have result : w.mem = constructed v.mem := by
    rw [finish, written, keep 1 (by decide), ra, link]
    rfl
  refine ⟨w, run, resume, spEq, (equal 8 (by decide)).trans (saved.trans ctx),
    equal 20 (by decide), ?_, result, result.symm ▸ constructed_initial v.mem,
    run.mapped image exec.2, helpers.after run⟩
  intro j hj
  by_cases isSp : j = 2
  · subst j
    exact spEq.trans top.symm
  apply equal
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
