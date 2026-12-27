import BtcLean.Impl.ISA.Symbolic.CodeImage
import BtcLean.Impl.ISA.X86.Wide.Stretch

/-!
  # Loaded functions on the wide x86-64 machine

  A proof runs the code of several functions of one program. They stay in
  memory because the program never writes executable bytes.

  Checked claims:
  * A loaded image stays loaded as long as only writable bytes change.
  * A stretch at a literal address leads to the conclusion of the run if its
    obligations hold.
  * A branch leads to the conclusion if both of its targets do.
-/

namespace BtcLean.Impl.ISA.X86.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)

/-- The image is in executable memory in the low canonical half. -/
def Loaded (p : Permissions) (i : CodeImage) (m : Memory) : Prop :=
  Mapped i.base i.bytes m ∧ Span (fun x => Canonical x ∧ p.executable x) i.base i.bytes.size

/-- All images of a family are in executable memory. -/
def Linked {κ : Type} (p : Permissions) (images : κ → CodeImage) (m : Memory) : Prop :=
  ∀ k, Loaded p (images k) m

variable {p : Permissions} {lib : Library} {post : State → Prop} {m heap : Memory}
  {i : CodeImage} {κ : Type} {images : κ → CodeImage} {pc a b : Word} {r : Nat → Word}
  {f : Flags} {fs : Word}

/-- A loaded image stays loaded. -/
theorem Loaded.frozen (h : Loaded p i m) (keep : Frozen (user p) m heap) : Loaded p i heap :=
  ⟨fun j lt => (keep _ ((user p).protectedCode _ (h.2.2 j lt))).trans (h.1 j lt), h.2⟩

/-- So does a family. -/
theorem Linked.frozen (h : Linked p images m) (keep : Frozen (user p) m heap) :
    Linked p images heap :=
  fun k => (h k).frozen keep

/-- A stretch at an address of a loaded image. -/
theorem leads_loaded (h : Loaded p i m) (joins : List Nat) (off fuel : Nat) (b : Stretch)
    (decoded : stretch i.bytes.toList joins fuel off (i.bytes.toList.drop off) = some b)
    (at_ : pc = i.base + BitVec.ofNat 64 off)
    (ok : b.owes p (fun s => Frozen (user p) m s.mem → Leads p lib s post) ⟨pc, r, f, m, fs⟩) :
    Leads p lib ⟨pc, r, f, m, fs⟩ post := by
  subst at_
  exact leads_stretch h.1 joins off fuel b decoded h.2 ok

/-- Both targets of a branch. -/
theorem leads_branch {c : Prop} [Decidable c] (yes : c → Leads p lib ⟨a, r, f, m, fs⟩ post)
    (no : ¬c → Leads p lib ⟨b, r, f, m, fs⟩ post) :
    Leads p lib ⟨if c then a else b, r, f, m, fs⟩ post := by
  split
  · exact yes ‹_›
  · exact no ‹_›

end BtcLean.Impl.ISA.X86.Wide
