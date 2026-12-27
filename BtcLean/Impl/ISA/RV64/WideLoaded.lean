import BtcLean.Impl.ISA.RV64.WideBlock
import BtcLean.Impl.ISA.Symbolic.CodeImage

/-!
  # Loaded functions on the wide RV64 machine

  A proof runs the code of several functions of one program. They stay in
  memory because the program never writes executable bytes.

  Checked claims:
  * A loaded image stays loaded as long as only writable bytes change.
  * A stretch at a literal address leads to the conclusion of the run if its
    obligations hold.
  * A branch leads to the conclusion if both of its targets do.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory State Text.Mapped)

/-- The image is in executable memory. -/
def Loaded (p : Permissions) (i : CodeImage) (m : Memory) : Prop :=
  Text.Mapped i.base i.bytes m ∧ TextAccess p i.base i.bytes.size

/-- All images of a family are in executable memory. -/
def Linked {κ : Type} (p : Permissions) (images : κ → CodeImage) (m : Memory) : Prop :=
  ∀ k, Loaded p (images k) m

variable {p : Permissions} {lib : Library} {post : State → Prop} {m heap : Memory}
  {i : CodeImage} {κ : Type} {images : κ → CodeImage} {pc a b : Word} {r : Nat → Word}

/-- A loaded image stays loaded. -/
theorem Loaded.frozen (h : Loaded p i m) (keep : Frozen p m heap) : Loaded p i heap :=
  ⟨keep.mapped h.1 h.2.2, h.2⟩

/-- So does a family. -/
theorem Linked.frozen (h : Linked p images m) (keep : Frozen p m heap) : Linked p images heap :=
  fun k => (h k).frozen keep

/-- A stretch at an address of a loaded image. -/
theorem leads_loaded (h : Loaded p i m) (joins : List Nat) (off fuel : Nat) (b : Stretch)
    (decoded : stretch i.bytes joins off fuel = some b) (even : Nat.beq (off % 2) 0 = true)
    (at_ : pc = i.base + BitVec.ofNat 64 off)
    (ok : b.owes p (fun s => Frozen p m s.mem → Leads p lib s post) ⟨pc, r, m⟩) :
    Leads p lib ⟨pc, r, m⟩ post := by
  subst at_
  exact leads_stretch h.1 joins off fuel b decoded (Nat.eq_of_beq_eq_true even) h.2 ok

/-- Both targets of a branch. -/
theorem leads_branch {c : Prop} [Decidable c] (yes : c → Leads p lib ⟨a, r, m⟩ post)
    (no : ¬c → Leads p lib ⟨b, r, m⟩ post) :
    Leads p lib ⟨if c then a else b, r, m⟩ post := by
  split
  · exact yes ‹_›
  · exact no ‹_›

end BtcLean.Impl.ISA.RV64.Wide
