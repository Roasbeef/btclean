import BtcLean.Impl.ISA.RV64.VerifyEval

/-!
  # The empty P2SH stack copy on RV64

  If P2SH is active, VerifyScript copies the stack after the first
  evaluation. Both endpoints are null, so no allocation is necessary.
  The two paths converge before the next pair of zero fills.

  Checked claims:
  * Both flag settings reach the next memset call with empty stacks.
  * The verifier still holds the correct first vector address.
  * Both linked evaluations return true after the four ordered library calls.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard canary : Word}

private theorem third (mapped : Text.Mapped base part m)
    (safe : DisjointRead sp 600 base part.size)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (headers : Stacks sp m) (saved : Saved m sp canary r)
    (ptr : regs 26 = sp + 56) (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 254, regs, m⟩ (fun t =>
      Fill base sp guard r 276 345 t ∧ t.regs 26 = sp + 56 ∧ t.regs 18 = regs 18 ∧
      readLE t.mem (sp + 8) 8 = readLE m (sp + 8) 8 ∧ Preserved sp (r 15) m t.mem ∧
      Saved t.mem sp canary r) := by
  have stack := live.1
  have fresh : Framed m m sp 600 := fun _ _ _ => rfl
  rv_block mapped
  rv_spill mapped safe stack write aligned
  rename_i current changed
  refine ⟨_, .refl, ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, ptr, rfl, ?_, ?_,
    saved.after (keeps_upper changed)⟩
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
  · dsimp only
    simpa (disch := decide) only [Stacks, DisjointRead.read_field] using headers
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field]
  · intro a n away
    exact changed _ _ (fun i hi => le_trans (by decide : 600 ≤ 720) (away.1 i hi))

private theorem atBase (m : Memory) (sp v : Word) :
    store64 m sp v = storeLE 8 m (sp + 0#64) v := by rw [BitVec.add_zero]

private theorem copyStack (mapped : Text.Mapped base part m)
    (safe : DisjointRead sp 600 base part.size)
    (access : Span p.readable sp 720) (write : Span p.writable sp 720)
    (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (headers : Stacks sp m)
    (ptr : regs 26 = sp + 56) (yes : regs 10 = 1)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 224, regs, m⟩ (fun t =>
      t.pc = base + 254 ∧ Live r sp guard t.regs ∧ t.regs 26 = sp + 56 ∧
      t.regs 18 = regs 18 ∧ readLE t.mem (sp + 8) 8 = r 13 &&& 1 ∧
      Stacks sp t.mem ∧ Framed m t.mem sp 600) := by
  have stack := live.1
  have fresh : Framed m m sp 600 := fun _ _ _ => rfl
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  rv_spill mapped safe stack write aligned
  rename_i after saved
  split
  · refine ⟨_, .refl, rfl, ?_, ptr, rfl, ?_, ?_, saved⟩
    · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
    · dsimp only
      simp only [Scan.read_eight, live.2.2.2.2.1]
    · dsimp only
      simpa (disch := decide) only [Stacks, DisjointRead.read_field] using headers
  · rv_block after
    rw [stack]
    refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
      Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
    simp (disch := decide) only [DisjointRead.read_field, headers.1, headers.2.1]
    have first : DataAccess p.writable sp 8 := by
      simpa using Spend.rvSlot (off := 0#64) (n := 8) write aligned
        (by decide) (by decide) (by decide)
    refine ⟨first, ?_⟩
    rw [atBase]
    apply resumeSpill mapped safe
    · exact Framed.write (by decide) saved
    intro current framed
    rv_block current
    rv_block current
    rw [stack]
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    refine ⟨_, .refl, rfl, ?_, ptr, rfl, ?_, ?_, Framed.write (by decide) framed⟩
    · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
    · dsimp only
      simp (disch := decide) only [store64, DisjointRead.read_field, Scan.read_eight,
        live.2.2.2.2.1]
    · dsimp only
      simp (disch := decide) only [Stacks, store64, DisjointRead.read_field, Scan.read_eight,
        true_and]
      exact ⟨headers.1, headers.2.1, headers.2.2.1, headers.2.2.2.1, headers.2.2.2.2.2⟩

/-- Both P2SH flag choices lead to the first zero fill for the second
evaluation, preserving the empty vector headers and saved registers. -/
theorem thirdFill {s : State} (mapped : Text.Mapped base part s.mem)
    (safe : DisjointRead sp 720 base part.size)
    (access : Span p.readable sp 720) (write : Span p.writable sp 720)
    (aligned : sp.toNat % 8 = 0)
    (back : Back base sp guard canary r m 224 s) (ex : TextAccess p base part.size) :
    CheckedArrives p s (fun t =>
      Fill base sp guard r 276 345 t ∧ t.regs 26 = sp + 56 ∧ t.regs 18 = s.regs 18 ∧
      readLE t.mem (sp + 8) 8 = r 13 &&& 1 ∧ Preserved sp (r 15) m t.mem ∧
      Saved t.mem sp canary r) := by
  obtain ⟨pc, rs, mem⟩ := s
  obtain ⟨dest, yes, ptr, live, prior, headers, saved⟩ := back
  dsimp only at dest yes ptr live prior headers saved mapped
  subst pc
  have small : DisjointRead sp 600 base part.size :=
    fun i hi => le_trans (by decide : 600 ≤ 720) (safe i hi)
  obtain ⟨⟨addr, rs', heap⟩, path, loc, kept, vec, w1, b1, empty, frame⟩ :=
    copyStack mapped small access write aligned live headers ptr yes ex
  dsimp only at loc kept vec w1 b1 empty frame
  subst addr
  have effect : Preserved sp (r 15) mem heap := fun a n away =>
    frame a n (fun i hi => le_trans (by decide : 600 ≤ 720) (away.1 i hi))
  obtain ⟨t, run, fill, pointer, w2, b2, change, intact⟩ :=
    third (frame.mapped small mapped) small write aligned kept empty
      (saved.after (keeps_upper frame)) vec ex
  exact ⟨t, path.trans run, fill, pointer, w2.trans w1, b2.trans b1,
    prior.trans (effect.trans change), intact⟩

open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

/-- The four external calls occur in order and both empty EvalScript
calls return true before VerifyScript inspects its final work stack. -/
theorem both {s : State} {bias fn : Word} {response : State → Option State}
    (ctx : Context p s.mem bias sp (r 15) fn)
    (env : Environment p s.mem (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response)
    (fill : Fill (bias + coreRV64VerifyScriptBase) sp guard r 168 217 s)
    (saved : Saved s.mem sp canary r)
    (sig : EmptyScript p s.mem sp (r 15) (r 10))
    (pk : EmptyScript p s.mem sp (r 15) (r 11)) :
    ∃ t, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386] s t ∧
      Back (bias + coreRV64VerifyScriptBase) sp guard canary r s.mem 328 t := by
  obtain ⟨u, first, _, back⟩ := runSig ctx env runtime fill saved sig
  have after := ctx.after back.2.2.2.2.1
  obtain ⟨v, path, request, ptr, _, _, kept, stable⟩ :=
    thirdFill after.text ctx.safe.1 ctx.read ctx.write ctx.words back ctx.exec
  obtain ⟨t, second, pc, ok, vec, live, changes, done⟩ :=
    runPk (ctx.after kept) (env.after kept) runtime request ptr stable (pk.after kept)
  exact ⟨t, first.append (Memset.Via.prepend path second), pc, ok,
    vec, live, kept.trans changes, done⟩

end BtcLean.Impl.ISA.RV64.Verify
