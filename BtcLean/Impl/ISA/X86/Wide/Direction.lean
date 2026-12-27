import BtcLean.Impl.ISA.X86.Direction
import BtcLean.Impl.ISA.X86.Wide.Thread

/-!
  # The direction flag on the wide x86-64 machine

  Slot 48 of the registers holds the direction flag. A decoded instruction
  names only the slots below it, and no instruction of the model writes the
  flag. So a run keeps it if the library does.

  Checked claims:
  * The destination registers of every decoded instruction lie below slot 48.
  * Every instruction and every run keep the direction flag.
  * Every conclusion of a run also holds together with the first direction flag.
-/

namespace BtcLean.Impl.ISA.X86.Wide

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- A register number of an operand is below `k`. -/
def Below (k : Nat) : Operand → Prop
  | .reg i => i < k
  | _ => True

/-- The numbers of the destination registers fit their banks. The byte registers
from 16 to 19 are the second bytes of the first four registers. -/
def Bounded : Instruction → Prop
  | .alu _ _ d _ | .not _ d | .neg _ d | .inc _ d | .dec _ d | .mov _ d _ | .setcc _ d
  | .turn _ _ d _ | .bts _ d _ | .btr _ d _ | .btc _ d _ | .store _ d _ | .storeHalf _ d _
  | .double _ _ d _ _ => Below 20 d
  | .extend _ _ _ d _ | .lea _ d _ | .cmov _ _ d _ | .imul _ d _ _ | .bsf _ d _ | .bsr _ d _
  | .tzcnt _ d _ | .bswap _ d | .pop d | .ofReal _ d _ => d < 20
  | .xchg _ d r | .xadd _ d r | .cmpxchg _ d r => Below 20 d ∧ r < 20
  | .move _ d _ => Below 16 d
  | .load _ d _ | .merge d _ | .half _ d _ | .lanes _ d _ | .shiftLanes _ _ d _
  | .shiftBytes _ d _ | .shuffle d _ _ | .shufpd d _ _ | .real _ d _ | .toReal _ d _ => d < 16
  | _ => True

/-- Every result of the parser has the property. -/
private def Yields {α : Type} (p : Parser α) (Q : α → Prop) : Prop :=
  ∀ bytes a rest, p bytes = some (a, rest) → Q a

private theorem pure_ {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Yields (pure a) Q := by
  intro bytes b rest run
  cases run
  exact h

private theorem fail_ {α : Type} {Q : α → Prop} : Yields (failure : Parser α) Q :=
  fun _ _ _ run => by cases run

private theorem bind_ {α β : Type} {p : Parser α} {f : α → Parser β} {P : α → Prop}
    {Q : β → Prop} (h : Yields p P) (k : ∀ a, P a → Yields (f a) Q) : Yields (p >>= f) Q := by
  intro bytes b rest run
  change (p bytes).bind (fun x => f x.1 x.2) = _ at run
  obtain ⟨⟨a, middle⟩, one, two⟩ := Option.bind_eq_some_iff.mp run
  exact k a (h _ _ _ one) _ _ _ two

private theorem any {α β : Type} {p : Parser α} {f : α → Parser β} {Q : β → Prop}
    (k : ∀ a, Yields (f a) Q) : Yields (p >>= f) Q :=
  bind_ (P := fun _ => True) (fun _ _ _ _ => trivial) fun a _ => k a

private theorem extended {rex b r : Nat} (h : r < 8) : extendReg rex b r < 16 := by
  unfold extendReg
  split <;> omega

private theorem byte_reg {n rex b r : Nat} (h : r < 8) :
    byteReg n rex (extendReg rex b r) < 20 := by
  have small : extendReg rex b r < 16 := extended h
  unfold byteReg
  split
  · rename_i eq
    have same : extendReg rex b r = r := by simp [extendReg, eq.2.1]
    omega
  · omega

private theorem wide_reg {rex b r : Nat} (h : r < 8) :
    byteReg 64 rex (extendReg rex b r) < 16 := by
  rw [byteReg, ite_eq_right (by omega)]
  exact extended h

private theorem address_ {fs : Bool} {rex n mode rm k : Nat}
    (h : byteReg n rex (extendReg rex 0 rm) < k) :
    Yields (address fs rex n mode rm) (Below k) := by
  unfold address
  split
  · exact any fun _ => pure_ h
  repeat' first
    | exact pure_ trivial
    | exact any fun _ => pure_ trivial
    | refine any fun _ => ?_
    | split

private theorem modRM_ {fs : Bool} {rex n k : Nat}
    (h : ∀ rm < 8, byteReg n rex (extendReg rex 0 rm) < k) :
    Yields (modRM fs rex n) fun a => a.1 < 8 ∧ Below k a.2 :=
  any fun _ => bind_ (address_ (h _ (Nat.mod_lt _ (by decide)))) fun _ b =>
    pure_ ⟨Nat.mod_lt _ (by decide), b⟩

private theorem pair_ {fs : Bool} {rex n k : Nat}
    (h : ∀ b, ∀ rm < 8, byteReg n rex (extendReg rex b rm) < k) :
    Yields (pair fs rex n) fun a => a.1 < k ∧ Below k a.2 :=
  bind_ (modRM_ (h 0)) fun _ b => pure_ ⟨h 2 _ b.1, b.2⟩

private theorem turned_ {op : Turn} {n : Nat} {d : Operand} {count : Option Nat}
    (h : Below 20 d) : Yields (turned op n d count) Bounded := by
  unfold turned
  split <;> exact any fun _ => any fun _ => pure_ h

/-- Follow the syntax of a decoder and check each instruction. -/
local macro "bounds " bound:term : tactic => `(tactic|
  ((repeat' first
    | exact fail_
    | exact turned_ (by assumption)
    | refine bind_ (pair_ fun _ _ lt => byte_reg lt) fun ⟨_, _⟩ ⟨_, _⟩ => ?_
    | refine bind_ (modRM_ $bound) fun ⟨_, _⟩ ⟨_, _⟩ => ?_
    | refine any fun _ => ?_
    | refine pure_ ?_
    | split
    | dsimp only)
   all_goals simp only [Bounded, Below, inMemory] at *
   all_goals first
     | trivial
     | assumption
     | exact ⟨‹_›, ‹_›⟩
     | exact extended ‹_›
     | exact (extended ‹_›).trans (by decide)
     | exact (extended (Nat.mod_lt _ (by decide))).trans (by decide)
     | exact byte_reg (Nat.mod_lt _ (by decide))
     | omega
     | contradiction
     | (cases ‹Operand› <;> dsimp only at * <;> first | trivial | omega)
     | (simp only [Prod.mk.injEq] at *
        casesm* _ ∧ _
        subst_vars
        assumption)))

private theorem lower_ {fs : Bool} {rex n code : Nat} : Yields (lower fs rex n code) Bounded := by
  unfold lower
  bounds fun _ lt => byte_reg lt

private theorem upper_ {fs : Bool} {rep rex n code : Nat} :
    Yields (upper fs rep rex n code) Bounded := by
  unfold upper
  bounds fun _ lt => byte_reg lt

private theorem escaped_ {fs : Bool} {rep rex n code : Nat} :
    Yields (escaped fs rep rex n code) Bounded := by
  unfold escaped
  bounds fun _ lt => byte_reg lt

private theorem vector_ {fs size : Bool} {rep rex code : Nat} :
    Yields (vector fs size rep rex code) Bounded := by
  unfold vector
  bounds fun _ lt => wide_reg lt

private theorem body_ {size lock fs : Bool} {rep first : Nat} :
    Yields (body size lock fs rep first) Bounded := by
  unfold body primary
  dsimp only
  repeat' first
    | exact vector_
    | refine bind_ escaped_ fun _ h => any fun _ => pure_ h
    | refine bind_ (P := Bounded) ?_ fun _ h => any fun _ => pure_ h
    | exact lower_
    | exact upper_
    | refine any fun _ => ?_
    | split

private theorem prefixed_ {k : Nat} : ∀ {size lock fs : Bool} {rep : Nat},
    Yields (prefixed size lock fs rep k) Bounded := by
  induction k with
  | zero => exact fail_
  | succ k ih =>
    intro size lock fs rep
    unfold prefixed
    refine any fun _ => ?_
    split
    all_goals first | exact ih | exact body_

/-- Every decoded instruction names only slots below the direction flag. -/
theorem decode_bounded {bytes rest : List (BitVec 8)} {op : Instruction}
    (h : decode bytes = some (op, rest)) : Bounded op := prefixed_ _ _ _ h

variable {p : Permissions} {lib : Library} {post : State → Prop} {s t : State}

private theorem put_slot {r : Nat → Word} {i : Nat} {v : Word} (lt : i < 48) :
    put r i v 48 = r 48 := by
  rw [put_apply, ite_eq_right (by omega : ¬48 = i)]

private theorem write_slot {n : Nat} {d : Operand} {v : BitVec n} (h : Below 20 d) :
    (write s n d v).regs 48 = s.regs 48 := by
  cases d with
  | reg i =>
    simp only [Below] at h
    simp only [write, putReg]
    split
    · exact put_slot (by omega)
    · exact put_slot (by omega)
  | _ => rfl

private theorem halves_slot {r : Nat → Word} {i : Nat} {v : Word × Word} (lt : i < 16) :
    putHalves r i v 48 = r 48 :=
  (put_slot (by unfold low; omega)).trans (put_slot (by unfold low; omega))

/-- Every instruction with these bounds keeps the direction flag. -/
theorem execute_slot {op : Instruction} {len : Nat} (bound : Bounded op)
    (h : execute op len s = some t) : t.regs 48 = s.regs 48 := by
  unfold execute at h
  cases op <;> simp only [Bounded] at bound <;>
    simp only [filled, copied, Option.map_eq_some_iff, Option.some.injEq] at h
  case alu op _ _ _ =>
    cases op <;> simp only [alu, Option.some.injEq, Option.map_eq_some_iff] at h
    case adc | sbb =>
      obtain ⟨_, -, rfl⟩ := h
      exact write_slot bound
    all_goals subst h
    all_goals first | rfl | exact write_slot bound
  case turn op _ _ _ =>
    cases op <;> simp only [turn, Option.some.injEq, Option.map_eq_some_iff] at h
    case rcl | rcr =>
      obtain ⟨_, -, rfl⟩ := h
      exact write_slot bound
    all_goals subst h
    all_goals exact write_slot bound
  case nop | test | bt | jmp | jump | compareReal =>
    subst h
    rfl
  case leave =>
    subst h
    dsimp only
    exact (put_slot (i := 5) (by decide)).trans (put_slot (i := 4) (by decide))
  case push | call | invoke =>
    subst h
    exact put_slot (r := s.regs) (i := 4) (v := s.regs 4 - 8) (by decide)
  case ret =>
    subst h
    exact put_slot (r := s.regs) (i := 4) (v := s.regs 4 + 8) (by decide)
  case pop =>
    subst h
    dsimp only
    exact (put_slot (by omega)).trans (put_slot (i := 4) (by decide))
  case not | neg | inc | dec | mov | extend | lea | imul | double | bts | btr | btc | bswap
      | store | storeHalf | ofReal =>
    subst h
    exact write_slot bound
  case signs =>
    subst h
    exact write_slot (d := .reg 2) (by decide : 2 < 20)
  case mul =>
    subst h
    exact (write_slot (d := .reg 2) (by decide : 2 < 20)).trans
      (write_slot (d := .reg 0) (by decide : 0 < 20))
  case div =>
    obtain ⟨_, -, rfl⟩ := h
    exact (write_slot (d := .reg 2) (by decide : 2 < 20)).trans
      (write_slot (d := .reg 0) (by decide : 0 < 20))
  case setcc | cmov =>
    obtain ⟨_, -, rfl⟩ := h
    exact write_slot bound
  case jcc =>
    obtain ⟨_, -, rfl⟩ := h
    rfl
  case bsf | bsr =>
    unfold scan at h
    split_ifs at h <;> cases h
    · rfl
    · exact write_slot bound
  case tzcnt =>
    split_ifs at h
    cases h
    exact write_slot bound
  case xchg =>
    subst h
    exact (write_slot (d := .reg _) bound.2).trans (write_slot bound.1)
  case xadd =>
    subst h
    split
    · exact (write_slot (d := .reg _) bound.2).trans (write_slot bound.1)
    · exact (write_slot bound.1).trans (write_slot (d := .reg _) bound.2)
  case cmpxchg =>
    subst h
    split
    · exact write_slot bound.1
    · exact write_slot (d := .reg 0) (by decide : 0 < 20)
  case repStosq | repStosd =>
    split_ifs at h
    cases h
    dsimp only
    exact (put_slot (i := 7) (by decide)).trans (put_slot (i := 1) (by decide))
  case repMovsq =>
    split_ifs at h
    cases h
    dsimp only
    exact (put_slot (i := 7) (by decide)).trans
      ((put_slot (i := 6) (by decide)).trans (put_slot (i := 1) (by decide)))
  case move =>
    split at h <;> cases h
    · exact halves_slot bound
    · rfl
  case load | lanes | shiftLanes | shiftBytes | shuffle | shufpd =>
    subst h
    exact halves_slot bound
  case merge | toReal =>
    subst h
    dsimp only
    exact put_slot (by unfold low; omega)
  case real =>
    obtain ⟨_, -, rfl⟩ := h
    exact put_slot (by unfold low; omega)
  case half =>
    subst h
    dsimp only
    exact put_slot (by split <;> unfold low <;> omega)

/-- A step keeps the direction flag. -/
theorem Step.direction (h : Step p s t) : t.regs 48 = s.regs 48 := by
  rcases h with ⟨_, _, dec, _, _, _, run, _⟩ | ⟨_, _, dec, _, _, _, _, run, _⟩
  · exact X86.execute_slot (firstDecode_bounded dec) run
  · exact execute_slot (decode_bounded dec) run

/-- A run keeps the direction flag. -/
theorem Trace.direction (h : Trace p s t) : t.regs 48 = s.regs 48 := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact step.direction.trans ih

/-- The replies of the library have the direction flag of the call. -/
def Straight (lib : Library) : Prop :=
  ∀ s t, lib.ready s → lib.reply s t → t.regs 48 = s.regs 48

/-- Every conclusion of a run also holds together with the first direction flag. -/
theorem Leads.straight {lib : Library} {post : State → Prop} (h : Leads p lib s post)
    (straight : Straight lib) : Leads p lib s fun t => post t ∧ t.regs 48 = s.regs 48 :=
  h (fun s => Leads p lib s fun t => post t ∧ t.regs 48 = s.regs 48)
    (fun _ done => .done ⟨done, rfl⟩)
    (fun _ _ path rest => Served.code path (rest.mono fun _ k =>
      ⟨k.1, k.2.trans (Trace.direction path)⟩))
    fun s ready some rest => .call ready some fun t reply =>
      (rest t reply).mono fun _ k => ⟨k.1, k.2.trans (straight s t ready reply)⟩

end BtcLean.Impl.ISA.X86.Wide
