import BtcLean.Impl.ISA.RV64.CoreGrowEnter
import BtcLean.Impl.ISA.X86.Slots

/-!
  # The live registers of FindAndDelete on RV64

  The function keeps the two objects, the end of the script and the number
  of matches in callee-saved registers during the whole scan.

  Checked claims:
  * Calls preserve the registers of the scan.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)

/-- The linked address of FindAndDelete. -/
abbrev delete : Word := coreRV64FindAndDeleteBase

/-- The words that the epilogue reads. -/
def deleteSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(104, guard), (120, g 27), (128, g 26), (136, g 25), (144, g 24), (152, g 23), (160, g 22),
    (168, g 21), (176, g 20), (184, g 19), (192, g 18), (200, g 9), (208, g 8), (216, back)]

/-- The addresses of the iterator and of the result, which every pass
reloads. -/
def deleteArgs (sp : Word) : List (Word × Word) := [(0, sp + 64#64), (8, sp + 72#64)]

/-- The registers that survive every pass. -/
structure DeleteLive (g r : Nat → Word) (sp script pattern last : Word) (found : Nat) :
    Prop where
  /-- The stack pointer. -/
  top : r 2 = sp
  /-- S3: the number of matches. -/
  found : r 19 = word found
  /-- S4: the inline capacity. -/
  small : r 20 = 28#64
  /-- S5: the pattern object. -/
  pattern : r 21 = pattern
  /-- S7: the end of the script. -/
  last : r 23 = last
  /-- S8: the script object. -/
  script : r 24 = script
  /-- S10: the address of the opcode. -/
  code : r 26 = sp + 60#64
  /-- The global pointer is the caller's. -/
  global : r 3 = g 3
  /-- The thread pointer is the caller's. -/
  thread : r 4 = g 4

variable {g r t : Nat → Word} {sp script pattern last : Word} {found : Nat}

/-- The registers of the scan survive when the listed registers do. -/
theorem DeleteLive.same (h : DeleteLive g r sp script pattern last found)
    (same : ∀ j ∈ [2, 3, 4, 19, 20, 21, 23, 24, 26], t j = r j) :
    DeleteLive g t sp script pattern last found :=
  ⟨(same 2 (by simp)).trans h.top, (same 19 (by simp)).trans h.found,
    (same 20 (by simp)).trans h.small, (same 21 (by simp)).trans h.pattern,
    (same 23 (by simp)).trans h.last, (same 24 (by simp)).trans h.script,
    (same 26 (by simp)).trans h.code, (same 3 (by simp)).trans h.global,
    (same 4 (by simp)).trans h.thread⟩

/-- A call preserves them. -/
theorem DeleteLive.call (h : DeleteLive g r sp script pattern last found) (top : t 2 = r 2)
    (kept : ∀ j ∈ saved, t j = r j) : DeleteLive g t sp script pattern last found :=
  h.same (by rw [saved_all] at kept; simp [top, kept])

end BtcLean.Impl.ISA.RV64.CoreSpend
