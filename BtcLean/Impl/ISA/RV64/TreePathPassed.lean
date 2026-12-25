import BtcLean.Impl.ISA.RV64.KeyPathRun
import BtcLean.Impl.ISA.RV64.TreePathScan

/-!
  # The state after verifyWitnessProgram for a script path on RV64

  The function returns to Step with an error, or with nil and a mark in the
  Taproot data. In both cases the caller finds its frame, its inputs and the
  engine unchanged, except for the pointer to the new Taproot data.

  Checked claims:
  * What a stretch of the function leaves alone gives the state that the caller
    needs, as after a key spend.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner inner)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (KeyPassed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {S g link vm wit cap o : Word}
  {D k n cost : Nat} {m heap : Memory} {t u : State} {ok : Prop}

/-- The inputs of the function after it has made the Taproot data. -/
abbrev Joined (I : Word → Prop) (vm o x : Word) : Prop := (I x ∨ Inner vm 440 x) ∨ Inner o 72 x

/-- The caller gets the verdict. -/
theorem passedOf (h : WitnessKeyPath.Filled p H S g D I vm o wit cap link k n m t)
    (f : GoFrame p H ⟨S, D, 40⟩ g I m m) (own : GoOwned p H ⟨S, D, 40⟩ I vm 440 m)
    (rest : Rests p H (S - word 384) g (D - 384) (Joined I vm o) t.mem cost heap)
    (ch : Changes [(o, 72)] heap u.mem) (pc : u.pc = link)
    (stack : u.regs 2 = S - word 384 + 384) (thread : u.regs 27 = g)
    (verdict : u.regs 10 = 0 ↔ ok) (marked : u.regs 10 = 0 → readLE u.mem (o + 64) 1 = 1) :
    KeyPassed p H ⟨S, D, 40⟩ g I vm o link (H.charge 72 + cost) ok m u := by
  have top : S - word 384 + word 384 = S := BitVec.sub_add_cancel _ _
  have new := h.new.after rest.grown
  have e : GoEffect p writerAssert H (S - word 384) [(o, 72)] 0 heap u.mem :=
    new.own (List.mem_singleton_self _) ch
  have total : H.Grown (H.charge 72 + cost) m u.mem := by
    simpa using (h.grown.trans rest.grown).trans e.grown
  have same : ∀ x, I x → u.mem x = m x := fun x mem =>
    (ch x fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact h.new.apart x mem).trans
      ((rest.frame.same x (.inl (.inl mem))).trans (h.same x (.inl mem)))
  have engine (off n : Nat) (fits : off + n ≤ 440) :
      readLE u.mem (vm + word off) n = readLE t.mem (vm + word off) n :=
    (ch.read (.single (h.place.2.2.field off n fits))).trans
      (rest.frame.read ((inner own.read.1 fits).mono fun _ => .inl))
  have gap : DisjointRead o 72 (S - word 384 + word 384) 8 :=
    (h.new.frame h.frame (off := 384) (l := 8) (show 392 ≤ 424 by decide)).flip
  have outer : readLE u.mem S 8 = readLE m S 8 := by
    have k := ((ch.read (.single gap)).trans rest.outer).trans h.slots.2.2
    rwa [top] at k
  refine ⟨pc, stack.trans top, thread, verdict, f.grow total same, e.cached rest.cached, outer,
    total, ⟨h.new.read, h.place.1, h.place.2.1, h.place.2.2, h.new.apart⟩,
    (engine 424 8 (by decide)).trans h.held, marked, fun off n fits part => ?_, new.after e.grown⟩
  refine (engine off n fits).trans ?_
  rcases part with part | part
  · refine Taproot.read_kept h.same ⟨by have := (own.read.field off n fits).1; omega,
      fun i hi => .inr ?_⟩
    change (vm + word off + word i - vm).toNat < 424
    dsimp only [word]
    bv_omega
  exact h.final off n part fits

end BtcLean.Impl.ISA.RV64.WitnessTree
