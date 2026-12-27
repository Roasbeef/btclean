import BtcLean.Impl.ISA.RV64.WideCall
import BtcLean.Impl.ISA.X86.CoreShaBack
import BtcLean.Impl.ISA.X86.Wide.Loaded

/-!
  # Function calls on the wide x86-64 machine

  A function theorem says that the code leads to a state in which the
  function has returned. The return address is the word at the stack pointer
  on entry. The caller resumes there with the word popped, the same thread
  base, a clear direction flag and the kept registers. The kept registers
  depend on the calling convention. The other registers are open.

  Checked claims:
  * A run to a return composes with the rest of the caller.
  * A return instruction with all kept registers restored is a return.
  * A jump to another function returns for the function that jumps.
-/

namespace BtcLean.Impl.ISA.X86.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)

/-- The kept registers of the System V convention: RBX, RBP and R12 to R15. -/
def saved : List Nat := [3, 5, 12, 13, 14, 15]

/-- The kept registers of the internal Go convention: the frame pointer, the
goroutine in R14 and the zero vector in X15. -/
def savedGo : List Nat := [5, 14, 46, 47]

/-- The direction flag is clear. -/
abbrev Forward (r : Nat → Word) : Prop := (r 48).getLsbD 0 = false

/-- The function entered in `s` has returned. It kept the registers `l` and
changed at most the ranges `rs`, and `out` holds of the registers and the
memory. -/
structure Returned (l : List Nat) (s : State) (rs : List (Word × Nat))
    (out : (Nat → Word) → Memory → Prop) (t : State) : Prop where
  /-- Control resumes at the return address. -/
  pc : t.pc = readLE s.mem (s.regs 4) 8
  /-- The return address is popped. -/
  top : t.regs 4 = s.regs 4 + 8#64
  /-- The kept registers. -/
  kept : Keeps l t.regs s.regs
  /-- The thread base is unchanged. -/
  tls : t.fsBase = s.fsBase
  /-- The direction flag is clear. -/
  direction : Forward t.regs
  /-- The memory that may differ. -/
  changes : Changes rs s.mem t.mem
  /-- The result. -/
  out : out t.regs t.mem

variable {p : Permissions} {lib : Library} {post : State → Prop} {m heap start : Memory}
  {pc pc' x v : Word} {r q : Nat → Word} {rs qs : List (Word × Nat)} {l : List Nat}
  {out out' : (Nat → Word) → Memory → Prop} {i j : Nat} {a b fs : Word} {f g : Flags} {s t : State}

/-- A return in the sense of the first model. -/
theorem Returned.of (h : CoreSha.Back s t) (changes : Changes rs s.mem t.mem)
    (ok : out t.regs t.mem) : Returned saved s rs out t :=
  ⟨h.pc, h.top, h.kept, h.tls, h.direction, changes, ok⟩

/-- A second write to the same register wins. -/
theorem put_same (r : Nat → Word) (i : Nat) (a b : Word) : put (put r i a) i b = put r i b := by
  funext k
  simp only [put_apply]
  split <;> rfl

/-- Writes to different registers commute. -/
theorem put_swap (r : Nat → Word) (a b : Word) (h : Nat.beq i j = false) :
    put (put r i a) j b = put (put r j b) i a := by
  have ne : i ≠ j := fun eq => by rw [eq, Nat.beq_refl] at h; cases h
  funext k
  simp only [put_apply]
  split <;> split <;> first | rfl | omega

/-- A register keeps its value when another one is written. -/
theorem put_skip (r : Nat → Word) (a : Word) (h : Nat.beq i j = false) : put r i a j = r j := by
  have ne : i ≠ j := fun eq => by rw [eq, Nat.beq_refl] at h; cases h
  exact ite_eq_right fun eq => ne eq.symm

/-- A register has the value that was written to it. -/
theorem put_hit (r : Nat → Word) (i : Nat) (a : Word) : put r i a i = a := ite_eq_left rfl

/-- Writing the value that a register has changes nothing. -/
theorem put_own (h : q i = a) : put q i a = q := by
  funext k
  rw [put_apply]
  split
  · rename_i eq; rw [eq, h]
  · rfl

/-- Remember a fact about the current memory. -/
theorem leads_have (claim : Memory → Prop) (h : claim m)
    (next : claim m → Leads p lib ⟨pc, r, f, m, fs⟩ post) : Leads p lib ⟨pc, r, f, m, fs⟩ post :=
  next h

/-- The run depends on the register file, not on the way it is written. -/
theorem leads_regs (h : q = r) (k : Leads p lib ⟨pc, r, f, m, fs⟩ post) :
    Leads p lib ⟨pc, q, f, m, fs⟩ post := h ▸ k

/-- Simplification of a run rewrites its state and leaves its goal alone. -/
@[congr] theorem leads_state {s t : State} (h : s = t) :
    Leads p lib s post = Leads p lib t post := by rw [h]

/-- A called function and the rest of its caller. The caller resumes with a
new register file that has the stack pointer and the kept registers of the
old one. -/
theorem leads_after
    (h : Leads p lib ⟨pc, r, f, m, fs⟩ (Returned l ⟨pc, r, f, m, fs⟩ rs out))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (k : ∀ q g heap, q 4 = r 4 + 8#64 → Keeps l q r → Forward q → Changes rs m heap →
      out q heap → Frozen (user p) m heap → Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨pc, r, f, m, fs⟩ post := by
  refine (h.frozen keep).bind fun t both => ?_
  obtain ⟨⟨at_, top, kept, tls, df, changes, out⟩, same⟩ := both
  obtain ⟨_, q, g, heap, seg⟩ := t
  change seg = fs at tls
  subst at_
  subst tls
  exact k q g heap top kept df changes out same

/-- The state behind a return instruction with the caller's registers. -/
theorem leads_back (at_ : x = readLE start (r 4) 8) (top : q 4 = r 4 + 8#64) (kept : Keeps l q r)
    (df : Forward q) (changes : Changes rs start heap) (ok : out q heap) :
    Leads p lib ⟨x, q, g, heap, fs⟩ (Returned l ⟨pc, r, f, start, fs⟩ rs out) :=
  .done ⟨at_, top, kept, rfl, df, changes, ok⟩

/-- A function that jumps to another function returns when that one does. -/
theorem leads_tail
    (h : Leads p lib ⟨pc', q, g, heap, fs⟩ (Returned l ⟨pc', q, g, heap, fs⟩ qs out'))
    (link : readLE heap (q 4) 8 = readLE start (r 4) 8) (top : q 4 = r 4) (kept : Keeps l q r)
    (changes : ∀ last, Changes qs heap last → Changes rs start last)
    (ok : ∀ regs last, Changes qs heap last → out' regs last → out regs last) :
    Leads p lib ⟨pc', q, g, heap, fs⟩ (Returned l ⟨pc, r, f, start, fs⟩ rs out) :=
  h.mono fun _ h => ⟨h.pc.trans link, h.top.trans (congrArg (· + 8#64) top),
    fun j mem => (h.kept j mem).trans (kept j mem), h.tls, h.direction, changes _ h.changes,
    ok _ _ h.changes h.out⟩

end BtcLean.Impl.ISA.X86.Wide
