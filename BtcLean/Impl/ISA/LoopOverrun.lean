import BtcLean.Impl.ISA.LoopCrammed
import BtcLean.Impl.ISA.LoopLink

/-!
  # An opcode that leaves more than 1,000 items

  If the first opcode of a witness script finds too many items and is a push,
  then Step returns an error after it, whatever the opcode did. So the proofs
  need little about the memory: the opcode returned an error, or the depth word
  is still above the limit. The table of the main stack may have moved. This
  module does not depend on the architecture.

  Checked claims:
  * The statement about a called function gives the one about its caller.
  * The link of the caller and the inputs outside the header keep their values.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ScriptError)

/-- The words that a push may change if the table of the main stack can move: also the address
and the capacity in the header. -/
def pushWords (j : Job) (conds : Word) (room : Nat) : List (Word × Nat) :=
  (j.pl.vm + 288, 24) :: cells j.pl conds room j.ctx.sigVersion

/-- The memory after an opcode that found more than 1,000 items. The word `err` is the type word
of the error. Without an error the main stack still has too many items, and the altstack is
empty. -/
def Overrun (j : Job) (v : Visit) (m : Memory) (err : Word) (heap : Memory) : Prop :=
  GoSpent j.H v.a.sp (slots v.a.sp :: pushWords j v.conds v.room)
      (j.fee + j.hoard v.st.validationWeight v.room) m heap ∧
    (err = 0 → (∃ k, 1000 < k ∧ k < 2 ^ 31 ∧ readLE heap (j.pl.vm + 296) 8 = word k) ∧
      readLE heap (j.pl.vm + 328) 8 = 0)

variable {j : Job} {v : Visit} {J : Word → Prop} {m mid heap out : Memory} {err : Word} {k : Nat}

/-- The cells of the loop are some of these words. -/
theorem push_wide {cost : Nat} (h : GoSpent j.H v.a.sp
      (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) cost m heap) :
    GoSpent j.H v.a.sp (slots v.a.sp :: pushWords j v.conds v.room) cost m heap :=
  h.wider (List.cons_subset_cons _ (List.subset_cons_self _ _)) le_rfl

/-- An error of the rule. -/
theorem After.overrun {e : ScriptError} (h : After j v m (.error e) err heap) :
    Overrun j v m err heap := ⟨push_wide h.spent, fun nil => absurd nil h.bad⟩

/-- What the function leaves is a result for its caller. -/
theorem Overrun.raise (h : Poised (j.under k) v m) (size : 48 ≤ k)
    (writes : Changes [(v.a.sp - word k, k), slots v.a.sp] m out)
    (done : Overrun j (v.lower k) out err heap) : Overrun (j.under k) v m err heap :=
  ⟨spent_raise (j := j) h size writes done.1, done.2⟩

/-- A result after stores to the frame and to the argument slots is also a
result from before these stores. -/
theorem Overrun.before (h : Poised j v m) (deep : k ≤ v.a.depth)
    (writes : Changes [(v.a.sp - word k, k), slots v.a.sp] m heap)
    (done : Overrun j v heap err out) : Overrun j v m err out :=
  ⟨spent_before h.frame h.area.2.ge deep writes done.1, done.2⟩

/-- Stores of the caller that take nothing from the heap can come first. -/
theorem Overrun.prepend (spent : GoSpent j.H v.a.sp
      (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) 0 m mid)
    (done : Overrun j (v.counted j.ctx) mid err heap) : Overrun j v m err heap :=
  ⟨by
    have := (push_wide spent).trans done.1
    rwa [Nat.zero_add] at this, done.2⟩

/-- Objects of a routine lie outside its stack area. -/
theorem owned_outside {p : RV64.Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop}
    {rs : List (Word × Nat)} (own : ∀ r ∈ rs, GoOwned p H a I r.1 r.2 m) :
    ∀ x, ¬a.Off x → Outside rs x := by
  intro x near r mem
  by_contra! inside
  have far := (own r mem).off.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at far
  exact near far

/-- The routine may write all these words. -/
theorem Crammed.owned (c : Crammed j v J m)
    (own : ∀ r ∈ cells j.pl v.conds v.room j.ctx.sigVersion, GoOwned j.p j.H v.a v.I r.1 r.2 m) :
    ∀ r ∈ pushWords j v.conds v.room, GoOwned j.p j.H v.a J r.1 r.2 m := by
  intro r mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact c.header
  · exact { own r mem with apart := fun x one => (own r mem).apart x (c.less x one) }

/-- The link of the caller survives. -/
theorem Overrun.link (h : Poised j v m) (c : Crammed j v J m) (done : Overrun j v m err heap) :
    readLE heap v.a.sp 8 = readLE m v.a.sp 8 :=
  link_spent (h.frame.fewer c.less c.guard) h.area.2 (c.owned h.holds.owned) done.1

/-- The inputs outside the header keep their values. -/
theorem Overrun.inputs (h : Poised j v m) (c : Crammed j v J m) (done : Overrun j v m err heap) :
    ∀ x, J x → heap x = m x := fun x mem => by
  have f := h.frame.fewer c.less c.guard
  refine done.1.kept x (f.safe x mem) fun r one => ?_
  rcases List.mem_cons.mp one with rfl | one
  · exact f.held.off_high (f.off x mem) (by have := h.area.2; change 8 + 40 ≤ v.a.top; omega)
  · exact (c.owned h.holds.owned r one).apart x mem

end BtcLean.Impl.ISA.Loop
