import BtcLean.Impl.ISA.RV64.Access

/-!
  # Returning from checked RV64 calls and loops

  A callee can receive a smaller writable footprint than its caller. The call
  rule protects every byte outside the footprint across JAL or JALR and
  the subsequent execution of the callee.

  Checked claims:
  * A call that retires a return to its link register can be composed with
    the caller's continuation, retaining the frame and saved registers.
  * A loop exits in a finite trace if each iteration exits or decreases a
    natural-valued measure while preserving its invariant.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV

/-- Every permission granted to the callee also belongs to the caller. -/
def Permissions.Within (q p : Permissions) : Prop :=
  (∀ x, q.executable x → p.executable x) ∧ (∀ x, q.readable x → p.readable x) ∧
  (∀ x, q.writable x → p.writable x)

/-- Enlarging the set of permitted bytes preserves access to an entire span. -/
theorem Span.mono {q p : Word → Prop} {a : Word} {n : Nat}
    (h : Span q a n) (le : ∀ x, q x → p x) : Span p a n :=
  ⟨h.1, fun i hi => le _ (h.2 i hi)⟩

private theorem data_mono {q p : Word → Prop} {a : Word} {n : Nat}
    (h : DataAccess q a n) (le : ∀ x, q x → p x) : DataAccess p a n :=
  ⟨h.1, h.2.mono le⟩

/-- A data access permitted for the callee is also permitted for the caller. -/
theorem Allowed.mono {q p : Permissions} {r : Nat → Word} {op : Instruction}
    (h : Allowed q r op) (le : q.Within p) : Allowed p r op := by
  cases op <;> first | exact h | exact data_mono h le.2.1 | exact data_mono h le.2.2

/-- A trace checked with a smaller footprint is checked in the caller's footprint. -/
theorem CheckedTrace.mono {q p : Permissions} {s t : State}
    (h : CheckedTrace q s t) (le : q.Within p) : CheckedTrace p s t := by
  induction h with
  | refl => exact .refl
  | tail _ last ih =>
    obtain ⟨align, op, n, dec, span, ok, stepEq⟩ := last
    exact ih.tail ⟨align, op, n, dec, span.mono le.1, ok.mono le, stepEq⟩

/-- Finite execution ends by retiring a decoded return, compressed or standard. -/
def Returns (p : Permissions) (s : State) (post : State → Prop) : Prop :=
  ∃ before after, CheckedTrace p s before ∧ (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧
    CheckedStep p before after ∧ post after

/-- A checked prefix followed by a finite return is a finite return. -/
theorem Returns.prepend {p : Permissions} {s t : State} {post : State → Prop}
    (h : CheckedTrace p s t) (rest : Returns p t post) : Returns p s post := by
  obtain ⟨before, after, path, ret, last, ok⟩ := rest
  exact ⟨before, after, h.trans path, ret, last, ok⟩

/-- A checked JAL or JALR writing x1 resumes at the next instruction when
the callee proves a finite return to its link address. The callee contract
supplies the saved-register equalities. The entire call preserves every
byte outside the callee's writable region. -/
theorem Returns.call {p q : Permissions} {s callee : State} {n : Nat}
    {saved : Nat → Prop} {out post : State → Prop}
    (le : q.Within p) (jump : CheckedStep p s callee)
    (link : (∃ disp, fetch s = some (.jal 1 disp, n)) ∨
      (∃ reg imm, fetch s = some (.jalr 1 reg imm, n)))
    (body : Returns q callee fun t => t.pc = callee.regs 1 ∧
      (∀ j, saved j → t.regs j = callee.regs j) ∧ out t)
    (resume : ∀ t, t.pc = s.pc + BitVec.ofNat 64 n → (∀ j, saved j → t.regs j = callee.regs j) →
      (∀ x, ¬q.writable x → t.mem x = s.mem x) → out t → Returns p t post) :
    Returns p s post := by
  have start : callee.regs 1 = s.pc + BitVec.ofNat 64 n ∧ callee.mem = s.mem := by
    obtain ⟨_, op, width, dec, _, _, effect⟩ := jump
    rcases link with ⟨disp, eq⟩ | ⟨reg, imm, eq⟩
    all_goals
      cases Option.some.inj (dec.symm.trans eq)
      subst callee
      exact ⟨rfl, rfl⟩
  obtain ⟨before, after, path, _, last, pc, regs, ok⟩ := body
  have done : CheckedTrace q callee after := path.tail last
  exact Returns.prepend ((done.mono le).head jump)
    (resume after (pc.trans start.1) regs (fun x hx =>
      (done.frame hx).trans (congrFun start.2 x)) ok)

/-- A loop reaches a finite return if each visit either finishes or reaches
another visit with a strictly smaller natural measure. -/
theorem Returns.loop {p : Permissions} {post : State → Prop}
    (inv : State → Prop) (rank : State → Nat)
    (iteration : ∀ s, inv s → Returns p s post ∨
      ∃ t, CheckedTrace p s t ∧ inv t ∧ rank t < rank s)
    {start : State} (initial : inv start) : Returns p start post := by
  induction start using (measure rank).wf.induction with
  | h s ih =>
    rcases iteration s initial with done | ⟨t, prefixSteps, next, smaller⟩
    · exact done
    · exact Returns.prepend prefixSteps (ih t smaller next)

end BtcLean.Impl.ISA.RV64
