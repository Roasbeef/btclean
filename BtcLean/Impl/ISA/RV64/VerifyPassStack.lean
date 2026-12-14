import BtcLean.Impl.ISA.RV64.VerifyPairs

/-!
  # Passing a live stack to the second interpreter on RV64

  Once the P2SH branch has been resolved, setting up execution
  data for the next script leaves the stack contents in place.

  Checked claims:
  * With P2SH off a successful first evaluation reaches the second
    call without copying the main stack or changing either header.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base bias sp guard canary fn : Word} {response : State → Option State} {s : State}

/-- From the common resume address the verifier requests the first
zero fill for the locking script without touching either vector. -/
theorem requestPk (mapped : Text.Mapped base part m)
    (safe : DisjointRead sp 600 base part.size)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (saved : Saved m sp canary r)
    (ptr : regs 26 = sp + 56) (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 254, regs, m⟩ (fun t =>
      FillArgs base sp guard r 276 345 t ∧ t.regs 26 = sp + 56 ∧ t.regs 18 = regs 18 ∧
      readLE t.mem (sp + 8) 8 = readLE m (sp + 8) 8 ∧ Preserved sp (r 15) m t.mem ∧
      Keeps sp 56 104 m t.mem ∧ Saved t.mem sp canary r) := by
  have stack := live.1
  have fresh : Framed m m sp 600 := fun _ _ _ => rfl
  rv_block mapped
  rv_spill mapped safe stack write aligned
  rename_i current changed
  refine ⟨_, .refl, ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩, ptr, rfl, ?_, ?_, ?_,
    saved.after (keeps_upper changed)⟩
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field]
  · intro a n away
    exact changed _ _ (fun i hi => le_trans (by decide : 600 ≤ 720) (away.1 i hi))
  · intro k lo hi
    dsimp only
    apply DisjointRead.read_field
    intro i
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    have bound := i.isLt
    omega

private theorem skipCopy (mapped : Text.Mapped base part m)
    (safe : DisjointRead sp 600 base part.size)
    (write : Span p.writable sp 720)
    (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (off : r 13 &&& 1 = 0)
    (ptr : regs 26 = sp + 56) (yes : regs 10 = 1)
    (ex : TextAccess p base part.size) :
    CheckedArrives p ⟨base + 224, regs, m⟩ (fun t =>
      t.pc = base + 254 ∧ Live r sp guard t.regs ∧ t.regs 26 = sp + 56 ∧
      t.regs 18 = regs 18 ∧ readLE t.mem (sp + 8) 8 = r 13 &&& 1 ∧
      Keeps sp 56 104 m t.mem ∧ Framed m t.mem sp 600) := by
  have stack := live.1
  have fresh : Framed m m sp 600 := fun _ _ _ => rfl
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  rv_spill mapped safe stack write aligned
  rename_i after saved
  rw [live.2.2.2.2.1, off] at saved
  rw [live.2.2.2.2.1, off, ite_eq_left (by decide)]
  refine ⟨_, .refl, rfl, ?_, ptr, rfl, ?_, ?_, saved⟩
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
  · dsimp only
    simp only [Scan.read_eight]
  · dsimp only
    intro k lo hi
    apply DisjointRead.read_field
    intro i
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    have bound := i.isLt
    omega

/-- With P2SH disabled, a successful scriptSig return reaches the
locking script with the same stack pointers, chosen witness, saved
caller state and live bytes outside the verifier frames and status. -/
theorem passStack (ctx : Context p s.mem bias sp (r 15) fn)
    (runtime : Memset.Runtime p fn response)
    (pc : s.pc = bias + coreRV64VerifyScriptBase + 224)
    (success : s.regs 10 = 1) (ptr : s.regs 26 = sp + 56)
    (live : Live r sp guard s.regs) (saved : Saved s.mem sp canary r)
    (off : r 13 &&& 1 = 0) :
    ∃ t, Memset.Via p fn response [sp + 345, sp + 386] s t ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 t ∧
      t.regs 18 = s.regs 18 ∧ readLE t.mem (sp + 8) 8 = r 13 &&& 1 ∧
      Written r sp canary s.mem t.mem := by
  obtain ⟨addr, regs, mem⟩ := s
  dsimp only at pc live saved ptr success ctx
  subst addr
  have small : DisjointRead sp 600 (bias + coreRV64VerifyScriptBase) part.size :=
    fun i hi => le_trans (by decide : 600 ≤ 720) (ctx.safe.1 i hi)
  obtain ⟨⟨loc, regs', heap⟩, skip, dest, active, vector, chosen, bit, words, frame⟩ :=
    skipCopy ctx.text small ctx.write ctx.words live off ptr success ctx.exec
  dsimp only at dest active vector chosen bit words frame
  subst loc
  have prior : Preserved sp (r 15) mem heap := fun a n safe =>
    frame a n (fun i hi => le_trans (by decide : 600 ≤ 720) (safe.1 i hi))
  obtain ⟨u, req, fill, pointer, w1, b1, effect, middle, intact⟩ :=
    requestPk (frame.mapped small ctx.text) small ctx.write ctx.words active
      (saved.after (keeps_upper frame)) vector ctx.exec
  have kept := prior.trans effect
  obtain ⟨t, path, args, w2, b2, final, headers, saves⟩ :=
    preparePkKeeping (ctx.after kept) runtime fill pointer intact
  exact ⟨t, Memset.Via.prepend (skip.trans req) path, args, w2.trans (w1.trans chosen),
    b2.trans (b1.trans bit), kept.trans final, words.trans (middle.trans headers), saves⟩

end BtcLean.Impl.ISA.RV64.Verify
