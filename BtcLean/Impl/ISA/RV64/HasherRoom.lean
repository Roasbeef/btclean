import BtcLean.Impl.ISA.RV64.HasherTexts
import BtcLean.Impl.ISA.StackNested

/-!
  # The stack block of nested routines

  The block of a routine includes the frames of its calls and the stack that
  the services use below them.

  Checked claims:
  * Every range of the block can be accessed.
  * Each nested routine has the environment that its proof requires.
-/

namespace BtcLean.Impl.ISA.RV64.Hasher

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open StackBlock (Nested spots)

/-- The stack block `z` around the stack pointer `sp`. -/
structure Room (p : Permissions) (z : Word × Nat) (sp : Word) : Prop where
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : sp.toNat % 16 = 0
  /-- The block is readable. -/
  read : Span p.readable (sp + z.1) z.2
  /-- The block is writable. -/
  write : Span p.writable (sp + z.1) z.2

variable {codes : List (Word × Array (BitVec 8))} {p : Permissions} {z : Word × Nat}
  {sp d : Word} {m : Memory} {os : List (Word × Nat)}

/-- A range of the block can be accessed. -/
theorem Room.part {ok : Word → Prop} (h : Span ok (sp + z.1) z.2) (o : Word) (n : Nat)
    (fit : (o - z.1).toNat + n ≤ z.2) : Span ok (sp + o) n := by
  have := h.field (o - z.1).toNat n fit
  rwa [StackBlock.rebase z] at this

/-- Every range of the block is writable. -/
theorem Room.own (h : Room p z sp) (fit : StackBlock.Within z os) :
    ∀ q ∈ spots sp os, Span p.writable q.1 q.2 := by
  intro q mem
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  exact Room.part h.write o.1 o.2 (fit o inside)

/-- The environment of a routine whose frame starts at offset `d`. -/
theorem Room.env (h : Room p z sp) (texts : Texts codes p m) (R : Routine)
    (mem : (R.base, R.code) ∈ codes) (fit : Nested z R.zone d) (even : d.toNat % 16 = 0) :
    Env R p (sp + d) m := by
  have shift : sp + d + Eval.WitnessHash.below.1 = sp + (d + Eval.WitnessHash.below.1) :=
    BitVec.add_assoc ..
  refine ⟨texts.routines _ mem, texts.services, ?_, ?_, ?_⟩
  · have := h.aligned
    rw [BitVec.toNat_add]
    omega
  · rw [shift]; exact Room.part h.read _ _ fit
  · rw [shift]; exact Room.part h.write _ _ fit

end BtcLean.Impl.ISA.RV64.Hasher
