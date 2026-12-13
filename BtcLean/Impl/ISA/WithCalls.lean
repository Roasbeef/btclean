import BtcLean.Impl.Btcd.RiscV.Execution
import BtcLean.Impl.ISA.X86.Block

/-!
  # Finite machine executions with external calls

  A trace alternates fetched instructions with calls admitted by an
  explicit relation. The final return is always a fetched instruction.
  A call may stand for several instructions. Replacing each such edge
  with an implementation trace preserves the return and postcondition.

  Checked claims:
  * Finite native prefixes and external calls compose at the same state.
  * Admitting additional calls preserves a finite path and its return.
  * If all external calls expand to native traces, the whole trace does.
  * The RV64 and x86-64 return predicates agree with the original machine
    predicates when no external calls are admitted.
-/

namespace BtcLean.Impl.ISA

section

variable {σ : Type} {step : σ → Option σ} {ret : σ → Prop}
  {call : σ → σ → Prop} {s t : σ} {post : σ → Prop}

/-- A finite path of ordinary machine steps and explicitly admitted calls. -/
abbrev Through (step : σ → Option σ) (call : σ → σ → Prop) :=
  Relation.ReflTransGen (fun s t => step s = some t ∨ call s t)

/-- The final instruction must itself be a successful machine return. -/
def WithCalls (step : σ → Option σ) (ret : σ → Prop) (call : σ → σ → Prop)
    (s : σ) (post : σ → Prop) : Prop :=
  ∃ before after, Through step call s before ∧ ret before ∧
    step before = some after ∧ post after

/-- Every fetched path is admitted independently of the call relation. -/
theorem Through.native (path : Relation.ReflTransGen (fun x y => step x = some y) s t) :
    Through step call s t :=
  Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) s t path

/-- If each call has a finite implementation, the path expands to a finite
machine execution with the same endpoints. -/
theorem Through.expand (path : Through step call s t)
    (impl : ∀ a b, call a b → Relation.ReflTransGen (fun x y => step x = some y) a b) :
    Relation.ReflTransGen (fun x y => step x = some y) s t := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
    rcases edge with h | h
    · exact ih.tail h
    · exact ih.trans (impl _ _ h)

/-- A finite path can precede a computation which retires a return. -/
theorem WithCalls.prepend (path : Through step call s t)
    (tail : WithCalls step ret call t post) : WithCalls step ret call s post := by
  obtain ⟨before, after, run, rest⟩ := tail
  exact ⟨before, after, path.trans run, rest⟩

/-- A computation returning to its actual continuation can be followed by
a second computation using the same call relation. -/
theorem WithCalls.bind {mid : σ → Prop} (first : WithCalls step ret call s mid)
    (resume : ∀ t, mid t → WithCalls step ret call t post) :
    WithCalls step ret call s post := by
  obtain ⟨before, after, path, _, last, next⟩ := first
  exact WithCalls.prepend (path.tail (.inl last)) (resume after next)

/-- A postcondition may forget facts established at the returned state. -/
theorem WithCalls.map {mid : σ → Prop} (first : WithCalls step ret call s mid)
    (weaken : ∀ t, mid t → post t) : WithCalls step ret call s post := by
  obtain ⟨before, after, path, dec, last, ok⟩ := first
  exact ⟨before, after, path, dec, last, weaken after ok⟩

/-- Enlarging the admitted call relation preserves a finite path. -/
theorem Through.weaken {other : σ → σ → Prop} (path : Through step call s t)
    (includeCall : ∀ a b, call a b → other a b) : Through step other s t :=
  Relation.ReflTransGen.mono (fun a b h => Or.imp_right (includeCall a b) h) s t path

/-- Adding other allowed calls does not change the final instruction or
the result of an existing execution. -/
theorem WithCalls.weaken {other : σ → σ → Prop} (run : WithCalls step ret call s post)
    (includeCall : ∀ a b, call a b → other a b) : WithCalls step ret other s post := by
  obtain ⟨before, after, path, rest⟩ := run
  exact ⟨before, after, Through.weaken path includeCall, rest⟩

/-- The machine returns with no external calls if and only if the same
return has an ordinary instruction trace. -/
theorem WithCalls.closed :
    WithCalls step ret (fun _ _ => False) s post ↔
      ∃ a b, Relation.ReflTransGen (fun x y => step x = some y) s a ∧
        ret a ∧ step a = some b ∧ post b := by
  constructor
  · rintro ⟨a, b, path, ok⟩
    exact ⟨a, b, Through.expand path (fun _ _ h => h.elim), ok⟩
  · rintro ⟨a, b, path, ok⟩
    exact ⟨a, b, Through.native path, ok⟩

end

namespace RV64

open BtcLean.Impl.Btcd.RiscV

/-- A finite RV64 trace with an explicit external relation and a retired RET. -/
abbrev Run := WithCalls step (fun s => readLE s.mem s.pc 4 = 0x8067)

/-- Every ordinary RV64 return is a return with external calls allowed. -/
theorem run_of_finishes {call : State → State → Prop} {s : State} {post : State → Prop}
    (run : Finishes s post) : Run call s post := by
  obtain ⟨before, after, path, ok⟩ := run
  exact ⟨before, after, Through.native path, ok⟩

/-- Disallowing all external calls recovers the original RV64 return predicate. -/
theorem run_closed {s : State} {post : State → Prop} :
    Run (fun _ _ => False) s post ↔ Finishes s post := WithCalls.closed

end RV64

namespace X86

/-- A finite x86-64 trace with an explicit external relation and a retired RET. -/
abbrev Run := WithCalls step
  (fun s => firstDecode (parcels s.mem s.pc) 15 = some (.ret, 1))

/-- Every ordinary x86-64 return is a return with external calls allowed. -/
theorem run_of_finishes {call : State → State → Prop} {s : State} {post : State → Prop}
    (run : Finishes s post) : Run call s post := by
  obtain ⟨before, after, path, ok⟩ := run
  exact ⟨before, after, Through.native path, ok⟩

/-- Disallowing all external calls recovers the original x86-64 return predicate. -/
theorem run_closed {s : State} {post : State → Prop} :
    Run (fun _ _ => False) s post ↔ Finishes s post := WithCalls.closed

end X86

end BtcLean.Impl.ISA
