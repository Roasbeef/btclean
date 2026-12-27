import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.RV64.CoreShaBack
import BtcLean.Impl.ISA.RV64.WideLoaded
import BtcLean.Impl.ISA.Symbolic.Words

/-!
  # Function calls on the wide RV64 machine

  A function theorem says that the code leads to a state in which the
  function has returned. Its caller resumes with the same stack pointer and
  the same callee-saved registers. The other registers are open.

  Checked claims:
  * After a return the registers are the open ones with the kept ones
    written over them.
  * A run to a return composes with the rest of the caller.
  * A jump to the link register with all kept registers restored is a return.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory State put put_apply reg)
open CoreSha (Back saved)

/-- The function entered in `s` has returned. It changed at most the ranges
`rs`, and `out` holds of the registers and the memory. -/
structure Returned (s : State) (rs : List (Word × Nat)) (out : (Nat → Word) → Memory → Prop)
    (t : State) : Prop extends Back s t where
  /-- The memory that may differ. -/
  changes : Changes rs s.mem t.mem
  /-- The result. -/
  out : out t.regs t.mem

/-- The listed registers have the same values in `u` as in `r`. -/
def Keeps (l : List Nat) (u r : Nat → Word) : Prop := ∀ j ∈ l, u j = r j

/-- The registers `q` after a call with the kept registers of `r`. -/
def resume (r q : Nat → Word) : Nat → Word :=
  put (put (put (put (put (put (put (put (put (put (put (put (put (put (put q
    27 (r 27)) 26 (r 26)) 25 (r 25)) 24 (r 24)) 23 (r 23)) 22 (r 22)) 21 (r 21)) 20 (r 20))
    19 (r 19)) 18 (r 18)) 9 (r 9)) 8 (r 8)) 4 (r 4)) 3 (r 3)) 2 (r 2)

variable {p : Permissions} {lib : Library} {post : State → Prop} {m heap start : Memory}
  {pc x : Word} {r q : Nat → Word} {rs : List (Word × Nat)} {out : (Nat → Word) → Memory → Prop}
  {i j : Nat} {a b : Word}

/-- A second write to the same register wins. -/
theorem put_same (r : Nat → Word) (i : Nat) (a b : Word) : put (put r i a) i b = put r i b := by
  funext k
  simp only [put_apply]
  split_ifs <;> rfl

/-- Writes to different registers commute. -/
theorem put_swap (r : Nat → Word) (a b : Word) (h : Nat.beq i j = false) :
    put (put r i a) j b = put (put r j b) i a := by
  have ne : i ≠ j := fun eq => by rw [eq, Nat.beq_refl] at h; cases h
  funext k
  simp only [put_apply]
  split_ifs <;> first | rfl | omega

/-- A register keeps its value when another one is written. -/
theorem put_skip (r : Nat → Word) (a : Word) (h : Nat.beq i j = false) : put r i a j = r j := by
  have ne : i ≠ j := fun eq => by rw [eq, Nat.beq_refl] at h; cases h
  rw [put_apply]
  split_ifs <;> first | rfl | omega

/-- A register has the value that was written to it. -/
theorem put_hit (r : Nat → Word) (a : Word) (h : Nat.beq i 0 = false) : put r i a i = a := by
  have ne : i ≠ 0 := fun eq => by rw [eq] at h; cases h
  rw [put_apply, ite_eq_right ne, ite_eq_left rfl]

/-- Register zero is zero. -/
theorem reg_zero (r : Nat → Word) : reg r 0 = 0#64 := rfl

/-- Every other register has its own value. -/
theorem reg_other (r : Nat → Word) (h : Nat.beq i 0 = false) : reg r i = r i :=
  ite_eq_right fun eq => by rw [eq] at h; cases h

/-- A write to register zero has no effect. -/
theorem put_none (r : Nat → Word) (a : Word) : put r 0 a = r := rfl

/-- Writing the value that a register has changes nothing. -/
theorem put_own (h : q i = a) : put q i a = q := by
  funext k
  simp only [put_apply]
  split_ifs with zero eq
  · rfl
  · rw [eq, h]
  · rfl

/-- The run depends on the register file, not on the way it is written. -/
theorem leads_regs (h : q = r) (k : Leads p lib ⟨pc, r, m⟩ post) : Leads p lib ⟨pc, q, m⟩ post :=
  h ▸ k

/-- Simplification of a run rewrites its state and leaves its goal alone. -/
@[congr] theorem leads_state {s t : State} (h : s = t) :
    Leads p lib s post = Leads p lib t post := by rw [h]

/-- The kept registers written over the open ones. -/
theorem resume_eq (top : q 2 = r 2) (kept : ∀ j ∈ saved, q j = r j) : resume r q = q := by
  rw [resume, put_own (kept 27 (by decide)), put_own (kept 26 (by decide)),
    put_own (kept 25 (by decide)), put_own (kept 24 (by decide)), put_own (kept 23 (by decide)),
    put_own (kept 22 (by decide)), put_own (kept 21 (by decide)), put_own (kept 20 (by decide)),
    put_own (kept 19 (by decide)), put_own (kept 18 (by decide)), put_own (kept 9 (by decide)),
    put_own (kept 8 (by decide)), put_own (kept 4 (by decide)), put_own (kept 3 (by decide)),
    put_own top]

/-- A called function and the rest of its caller. -/
theorem leads_call (h : Leads p lib ⟨pc, r, m⟩ (Returned ⟨pc, r, m⟩ rs out))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (k : ∀ q heap, Changes rs m heap → Frozen p m heap → out q heap →
      Leads p lib ⟨r 1, resume r q, heap⟩ post) : Leads p lib ⟨pc, r, m⟩ post := by
  refine (h.frozen keep).bind fun t both => ?_
  obtain ⟨⟨⟨at_, top, kept⟩, changes, out⟩, same⟩ := both
  obtain ⟨_, q, heap⟩ := t
  subst at_
  have := k q heap changes same out
  rwa [resume_eq top kept] at this

/-- The value of a kept register. -/
theorem Keeps.at {l : List Nat} (h : Keeps l q r) (mem : l.contains i = true) : q i = r i :=
  h i (List.contains_iff_mem.mp mem)

/-- An empty list keeps nothing. -/
theorem keeps_nil : Keeps [] q r := fun _ mem => by cases mem

/-- One more kept register. -/
theorem keeps_cons {l : List Nat} (h : q i = r i) (k : Keeps l q r) : Keeps (i :: l) q r :=
  List.forall_mem_cons.mpr ⟨h, k⟩

/-- A called function and the rest of its caller. The caller resumes with a
new register file that has the stack pointer and the saved registers of the
old one. -/
theorem leads_after (h : Leads p lib ⟨pc, r, m⟩ (Returned ⟨pc, r, m⟩ rs out))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (k : ∀ q heap, q 2 = r 2 → Keeps saved q r → Changes rs m heap → out q heap →
      Frozen p m heap → Leads p lib ⟨r 1, q, heap⟩ post) : Leads p lib ⟨pc, r, m⟩ post := by
  refine (h.frozen keep).bind fun t both => ?_
  obtain ⟨⟨⟨at_, top, kept⟩, changes, out⟩, same⟩ := both
  obtain ⟨_, q, heap⟩ := t
  subst at_
  exact k q heap top kept changes out same

/-- A return through the link register with the caller's registers. -/
theorem leads_back (link : (r 1).toNat % 2 = 0) (at_ : x = r 1) (top : q 2 = r 2)
    (kept : Keeps saved q r) (changes : Changes rs start heap) (ok : out q heap) :
    Leads p lib ⟨x &&& 18446744073709551614#64, q, heap⟩ (Returned ⟨pc, r, start⟩ rs out) := by
  refine .done ⟨⟨?_, top, kept⟩, changes, ok⟩
  subst at_
  exact Symbolic.even_target _ link

/-- The end of a function whose last call returns to the caller. -/
theorem leads_tail (at_ : x = r 1) (top : q 2 = r 2) (kept : Keeps saved q r)
    (changes : Changes rs start heap) (ok : out q heap) :
    Leads p lib ⟨x, q, heap⟩ (Returned ⟨pc, r, start⟩ rs out) :=
  .done ⟨⟨at_, top, kept⟩, changes, ok⟩

/-- A return through the link register. -/
theorem leads_return (link : (r 1).toNat % 2 = 0) (at_ : x = r 1)
    (kept : q 2 = r 2 ∧ q 3 = r 3 ∧ q 4 = r 4 ∧ q 8 = r 8 ∧ q 9 = r 9 ∧ q 18 = r 18 ∧
      q 19 = r 19 ∧ q 20 = r 20 ∧ q 21 = r 21 ∧ q 22 = r 22 ∧ q 23 = r 23 ∧ q 24 = r 24 ∧
      q 25 = r 25 ∧ q 26 = r 26 ∧ q 27 = r 27)
    (changes : Changes rs start heap) (ok : out q heap) :
    Leads p lib ⟨x &&& 18446744073709551614#64, q, heap⟩ (Returned ⟨pc, r, start⟩ rs out) := by
  refine .done ⟨⟨?_, kept.1, fun j mem => ?_⟩, changes, ok⟩
  · subst at_
    exact Symbolic.even_target _ link
  · obtain ⟨_, h3, h4, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩ := kept
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> assumption

end BtcLean.Impl.ISA.RV64.Wide
