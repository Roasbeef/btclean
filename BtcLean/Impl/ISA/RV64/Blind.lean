import BtcLean.Impl.ISA.Hiding
import BtcLean.Impl.ISA.Linking
import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.RV64.Served

/-!
  # RV64 code that cannot see some ranges

  Permissions that include no byte of a range rule out each access to it. So
  the code behaves the same for each content of the range. It fetches no
  instruction from there, and it neither loads nor stores there.

  Checked claims:
  * `CheckedStep.unhide`: a step with the ranges out of sight is a step on the
    whole memory, and it writes only where it may.
  * `Served.unhide`: the same for a run whose library functions do not see the
    ranges either.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV

/-- The state with the bytes of `blank` in the ranges `rs`. -/
def hidden (rs : List (Word × Nat)) (blank : Memory) (s : State) : State :=
  { s with mem := hide rs blank s.mem }

/-- The permissions include no byte of the ranges. -/
structure Permissions.Blind (q : Permissions) (rs : List (Word × Nat)) : Prop where
  /-- No instruction comes from there. -/
  executable : ∀ x, q.executable x → Outside rs x
  /-- No load reads there. -/
  readable : ∀ x, q.readable x → Outside rs x
  /-- No store writes there. -/
  writable : ∀ x, q.writable x → Outside rs x

variable {p q : Permissions} {rs : List (Word × Nat)} {blank : Memory} {s t : State}
  {lib low : Library} {post : State → Prop} {permit : Word → Prop} {a : Word} {n : Nat}

/-- An accessible range misses them. -/
theorem Span.sees (h : Span permit a n) (out : ∀ x, permit x → Outside rs x) : Clear rs a n :=
  fun r mem i lt => out _ (h.2 i lt) r mem

/-- A fetch does not depend on them. -/
private theorem fetch_hidden {pair : Instruction × Nat} (h : fetch (hidden rs blank s) = some pair)
    (gap : Clear rs s.pc pair.2) : fetch s = some pair := by
  have short (n : Nat) (le : n ≤ pair.2) :
      readLE (hidden rs blank s).mem (hidden rs blank s).pc n = readLE s.mem s.pc n :=
    hide_read fun r mem i lt => gap r mem i (by omega)
  have width : pair.2 = 2 ∨ pair.2 = 4 := by
    unfold fetch at h
    dsimp only at h
    split at h <;> simp only [Option.map_eq_some_iff] at h <;> obtain ⟨_, _, rfl⟩ := h <;> simp
  unfold fetch at h ⊢
  dsimp only at h ⊢
  rw [short 2 (by omega)] at h
  split at h
  · have four : pair.2 = 4 := by
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      rfl
    rw [short 4 (by omega)] at h
    simp_all
  · simp_all

/-- Neither does the effect of an allowed instruction. -/
private theorem execute_hidden {op : Instruction} (blind : q.Blind rs) (width : Nat)
    (ok : Allowed q s.regs op) :
    execute op width (hidden rs blank s) = hidden rs blank (execute op width s) := by
  cases op
  case lb d a v =>
    have out := blind.readable _ (ok.2.2 0 (by decide))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at out
    simp only [execute, hidden, hide_changes _ out]
  all_goals first
    | rfl
    | simp only [execute, hidden, hide_read (ok.2.sees blind.readable)]
    | simp only [execute, hidden, store64, hide_store (ok.2.sees blind.writable)]

/-- Only bytes that the permissions let the code write differ. -/
def Permissions.Unwritten (q : Permissions) (m heap : Memory) : Prop :=
  ∀ x, ¬q.writable x → heap x = m x

/-- Unchanged memory. -/
theorem Permissions.Unwritten.refl {m : Memory} : q.Unwritten m m := fun _ _ => rfl

/-- Two runs in a row. -/
theorem Permissions.Unwritten.trans {m heap out : Memory} (h : q.Unwritten m heap)
    (k : q.Unwritten heap out) : q.Unwritten m out := fun x no => (k x no).trans (h x no)

/-- The ranges out of sight are such bytes. -/
theorem Permissions.Unwritten.same {m heap : Memory} (h : q.Unwritten m heap)
    (blind : q.Blind rs) : Same rs m heap := fun x own => h x fun yes => own (blind.writable x yes)

/-- A step that does not see the ranges is a step on the whole memory. It
leaves them alone. -/
theorem CheckedStep.unhide (h : CheckedStep q (hidden rs blank s) t) (blind : q.Blind rs)
    (le : q.Within p) :
    ∃ u, CheckedStep p s u ∧ hidden rs blank u = t ∧ q.Unwritten s.mem u.mem := by
  obtain ⟨even, op, n, dec, ex, ok, rfl⟩ := h
  have same := execute_hidden (s := s) (blank := blank) blind n ok
  exact ⟨execute op n s, ⟨even, op, n, fetch_hidden dec (ex.sees blind.executable), ex.mono le.1,
    Allowed.mono ok le, rfl⟩, same.symm, fun x no => Allowed.frame (s := s) n ok no⟩

/-- The library `low` answers the calls of `lib` on the whole memory. Its
functions do not depend on the ranges. They write only where their caller
could write. -/
def Behind (q : Permissions) (rs : List (Word × Nat)) (blank : Memory) (lib low : Library) :
    Prop :=
  ∀ s, lib.ready (hidden rs blank s) → low.ready s ∧ (∃ t, low.reply s t) ∧
    ∀ t, low.reply s t →
      lib.reply (hidden rs blank s) (hidden rs blank t) ∧ q.Unwritten s.mem t.mem

/-- A run that does not see the ranges is a run on the whole memory. It
leaves them alone. -/
theorem Served.unhide (h : Served q lib post (hidden rs blank s)) (blind : q.Blind rs)
    (le : q.Within p) (behind : Behind q rs blank lib low) :
    Served p low (fun t => post (hidden rs blank t) ∧ q.Unwritten s.mem t.mem) s := by
  refine ISA.Served.link (view := hidden rs blank) h (fun u t one kept => ?_)
    (fun u ready kept => ?_) .refl
  · obtain ⟨v, step, seen, same⟩ := one.unhide blind le
    exact ⟨v, step, seen, kept.trans same⟩
  · obtain ⟨admitted, some, allowed⟩ := behind u ready
    exact .call admitted some fun t reply =>
      .done ⟨(allowed t reply).1, kept.trans (allowed t reply).2⟩

end BtcLean.Impl.ISA.RV64
