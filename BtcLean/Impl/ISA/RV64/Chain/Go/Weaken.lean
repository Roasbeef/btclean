import BtcLean.Impl.ISA.RV64.Chain.Go.Ready

/-!
  # A Go function on RV64 that can start in more ways

  Checked claims:
  * `Ready.input`: the function may also rely on any inputs, because no range
    to write has inputs.
  * `Ready.cheaper`: it may take less from the heap.
  * `Ready.shallower`: it may need less stack.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {rs l : List (Word × Nat)}
  {s : Word × Nat} {depth cost cost' : Nat}

private theorem separate_input (h : Separate rs l) (able : ∀ r ∈ rs, Able G S r)
    (own : Within S.I s) : Separate rs (s :: l) := by
  induction rs with
  | nil => trivial
  | cons a rs ih =>
    refine ⟨fun t mem => ?_, ih h.2 fun r mem => able r (.tail _ mem)⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact h.1 t (List.mem_append_left _ mem)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact fun x hit other => (able a (.head _) x hit).2.2 (own x other)
      · exact h.1 t (List.mem_append_right _ mem)

/-- The function may also rely on inputs. -/
theorem Ready.input (h : Ready G S r m rs l depth cost) (own : Within S.I s) :
    Ready G S r m rs (s :: l) depth cost :=
  { h with
    shown := List.forall_mem_cons.mpr ⟨fun x hit =>
      have own := own x hit
      ⟨h.world.live x own, h.world.plain x own, (h.world.off x own).imp_right
        h.stack.high.trans⟩, h.shown⟩
    separate := separate_input h.separate h.able own }

/-- The function may take less from the heap. -/
theorem Ready.cheaper (h : Ready G S r m rs l depth cost) (le : cost' ≤ cost) :
    Ready G S r m rs l depth cost' :=
  { h with room := le.trans h.room }

/-- The function may need less stack. -/
theorem Ready.shallower {less : Nat} (h : Ready G S r m rs l depth cost) (le : less ≤ depth) :
    Ready G S r m rs l less cost :=
  { h with stack := { h.stack with
      low := by have := h.stack.low; omega
      bound := by have := h.stack.bound; omega } }

end BtcLean.Impl.ISA.RV64.Go
