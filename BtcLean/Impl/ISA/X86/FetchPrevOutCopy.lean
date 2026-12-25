import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.X86.FetchPrevOutNone

/-!
  # The copies of the outpoint in the x86-64 output lookup

  fetchInputPrevOut passes the outpoint of the input to the fetcher by value.
  It copies the 36 bytes to its frame and from there to the argument area.

  Checked claims:
  * Both copies move all 36 bytes and write to nothing else.
-/

namespace BtcLean.Impl.ISA.X86.FetchPrevOut

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m : Memory} {sp fs src : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- A move of a vector register adds sixteen bytes. -/
theorem _root_.BtcLean.Impl.ISA.PieceCopy.vector {heap : Memory} {dst : Word} {n o : Nat}
    {done : Nat → Prop} (h : PieceCopy m heap dst src n done) (apart : DisjointRead dst n src n)
    (fit : o + 16 ≤ n) (short : n < 2 ^ 64) :
    PieceCopy m (storeLE 8 (storeLE 8 heap (dst + word o) (readLE heap (src + word o) 8))
      (dst + word (o + 8)) (readLE heap (src + word (o + 8)) 8)) dst src n
      (fun j => done j ∨ o ≤ j ∧ j < o + 16) := by
  have one := h.move (w := 8) (o := o) apart (by decide) (by omega) short
  have two := one.move (w := 8) (o := o + 8) apart (by decide) (by omega) short
  have aside : readLE (storeLE 8 heap (dst + word o) (readLE heap (src + word o) 8))
      (src + word (o + 8)) 8 = readLE heap (src + word (o + 8)) 8 :=
    ((apart.storeField o 8 (by omega)).field (o + 8) 8 (by omega)).read_store heap _
  rw [aside] at two
  refine ⟨two.changes, fun j lt some => two.bytes j lt ?_⟩
  rcases some with old | ⟨low, high⟩
  · exact .inl (.inl old)
  by_cases first : j < o + 8
  · exact .inl (.inr ⟨low, first⟩)
  exact .inr ⟨by omega, by omega⟩

/-- One vector move of the copy. -/
theorem transferVector {base pc : Word} {code : Array (BitVec 8)} {heap : Memory} {dst : Word}
    {n o : Nat} {done : Nat → Prop} {post : State → Prop} {a0 a1 b0 b1 : Word}
    (text : Mapped base code m) (safe : DisjointRead dst n base code.size)
    (read : UserSpan p.readable src n) (write : UserSpan p.writable dst n)
    (gap : DisjointRead dst n src n) (prior : PieceCopy m heap dst src n done)
    (fit : o + 16 ≤ n) (short : n < 2 ^ 64) (at0 : a0 = src + word o) (at1 : b0 = dst + word o)
    (at2 : a1 = src + word (o + 8)) (at3 : b1 = dst + word (o + 8))
    (next : ∀ out, Mapped base code out →
      PieceCopy m out dst src n (fun j => done j ∨ o ≤ j ∧ j < o + 16) →
      CheckedArrives p ⟨pc, r, f, out, fs⟩ post) :
    UserSpan p.readable a0 16 ∧ UserSpan p.writable b0 16 ∧
    CheckedArrives p ⟨pc, r, f, storeLE 8 (storeLE 8 heap b0 (readLE heap a0 8)) b1
      (readLE heap a1 8), fs⟩ post := by
  subst at0 at1 at2 at3
  have copied := prior.vector gap fit short
  exact ⟨read.field o 16 fit, write.field o 16 fit,
    next _ (copied.changes.mapped (.single safe) text) copied⟩

local macro "at_" : tactic => `(tactic| (simp only [word]; bv_decide))

/-- The first copy ends in the frame of the function. -/
theorem copyIn
    (mapped : Mapped btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut m)
    (ex : UserSpan p.executable btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut.size)
    (safe : DisjointRead (sp + 60) 36 btcdAMD64FetchInputPrevOutBase
      btcdAMD64FetchInputPrevOut.size)
    (stack : r 4 = sp + 8) (row : r 1 = src) (read : UserSpan p.readable src 36)
    (write : UserSpan p.writable (sp + 60) 36) (gap : DisjointRead (sp + 60) 36 src 36) :
    CheckedArrives p ⟨btcdAMD64FetchInputPrevOutBase + 164, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FetchInputPrevOutBase + 197 ∧ t.regs 2 = sp + 60 ∧ t.fsBase = fs ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.regs 46 = r 46 ∧
      t.regs 47 = r 47 ∧
      PieceCopy m t.mem (sp + 60) src 36 fun _ => True) := by
  x86_block mapped 197
  simp only [zeroAdd, stack, row]
  refine transferVector (o := 0) mapped safe read write gap .start (by decide) (by decide) (by at_)
    (by at_) (by at_) (by at_) fun out image one => ?_
  x86_block image 197
  simp only [zeroAdd, row]
  refine transferVector (o := 16) mapped safe read write gap one (by decide) (by decide) (by at_)
    (by at_) (by at_) (by at_) fun out image two => ?_
  x86_block image 197
  simp only [zeroAdd, row]
  refine transferVector (o := 20) mapped safe read write gap two (by decide) (by decide) (by at_)
    (by at_) (by at_) (by at_) fun out image three => ?_
  refine ⟨by dsimp only; decide, _, .refl, by change _ + _ = _; decide, rfl, rfl,
    stack, rfl, rfl, rfl, rfl, three.all (by omega)⟩

/-- The second copy ends in the argument area. -/
theorem copyOut
    (mapped : Mapped btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut m)
    (ex : UserSpan p.executable btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut.size)
    (safe : DisjointRead (sp + 8) 36 btcdAMD64FetchInputPrevOutBase
      btcdAMD64FetchInputPrevOut.size)
    (stack : r 4 = sp + 8) (row : r 2 = src) (read : UserSpan p.readable src 36)
    (write : UserSpan p.writable (sp + 8) 36) (gap : DisjointRead (sp + 8) 36 src 36) :
    CheckedArrives p ⟨btcdAMD64FetchInputPrevOutBase + 209, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FetchInputPrevOutBase + 240 ∧ t.fsBase = fs ∧
      t.regs 1 = r 1 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      PieceCopy m t.mem (sp + 8) src 36 fun _ => True) := by
  x86_block mapped 240
  simp only [zeroAdd, stack, row]
  refine transferVector (o := 0) mapped safe read write gap .start (by decide) (by decide) (by at_)
    (by at_) (by at_) (by at_) fun out image one => ?_
  x86_block image 240
  simp only [zeroAdd, row]
  refine transferVector (o := 16) mapped safe read write gap one (by decide) (by decide) (by at_)
    (by at_) (by at_) (by at_) fun out image two => ?_
  x86_block image 240
  simp only [zeroAdd, row]
  refine transferVector (o := 20) mapped safe read write gap two (by decide) (by decide) (by at_)
    (by at_) (by at_) (by at_) fun out image three => ?_
  refine ⟨by dsimp only; decide, _, .refl, by change _ + _ = _; decide, rfl, rfl,
    stack, rfl, rfl, rfl, rfl, three.all (by omega)⟩

end BtcLean.Impl.ISA.X86.FetchPrevOut
