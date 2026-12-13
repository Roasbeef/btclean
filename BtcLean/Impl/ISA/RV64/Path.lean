import BtcLean.Impl.ISA.RV64.Block

/-!
  # Shared RV64 block paths for existing and permission-checked proofs

  Loops and calls use a sequence of intermediate machine states.
  The trace checks each instruction and each memory operand against
  the supplied map. Without a map it specializes to the original trace.

  Checked claims:
  * A decoded block on a mapped path gives a checked trace.
  * The same continuation gives the original execution without a map.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV

/-- A path step checks access against the permission map when supplied. -/
def PathStep (mode : Option Permissions) : State → State → Prop :=
  match mode with
  | none => fun s t => step s = some t
  | some p => CheckedStep p

/-- A finite path reaches a state satisfying the continuation. -/
def ArrivesWith (mode : Option Permissions) (s : State) (post : State → Prop) : Prop :=
  ∃ t, Relation.ReflTransGen (PathStep mode) s t ∧ post t

private theorem plainPath {s : State} {post : State → Prop} {b : Block}
    (h : b.checkedPre none (fun t => ArrivesWith none t post) post s) :
    b.pre (fun t => Arrives t post) (fun t => Arrives t post) s := by
  induction b generalizing s with
  | next _ _ _ ih => exact ih h.2
  | exit => exact h.2
  | ret => exact ⟨_, .refl, h.2⟩

/-- One checked block can feed an intermediate continuation under
either memory model. A supplied map checks every access. -/
theorem arrivesWith_block {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Text.Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b) (fits : code.size ≤ 2 ^ 64)
    {mode : Option Permissions} {r : Nat → Word} {post : State → Prop}
    (even : off % 2 = 0) (ex : Need mode (fun p => TextAccess p base code.size))
    (ok : b.checkedPre mode (fun s => ArrivesWith mode s post) post
      ⟨base + BitVec.ofNat 64 off, r, m⟩) :
    ArrivesWith mode ⟨base + BitVec.ofNat 64 off, r, m⟩ post := by
  cases mode with
  | none => exact arrives_block mapped joins off fuel b decoded fits (plainPath ok)
  | some p => exact checked_arrives_block mapped joins off fuel b decoded even (ex p rfl) ok

end BtcLean.Impl.ISA.RV64
