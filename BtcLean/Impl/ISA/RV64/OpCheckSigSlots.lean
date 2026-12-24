import BtcLean.Impl.ISA.RV64.GoBox
import BtcLean.Impl.ISA.RV64.OpCheckSigCall

/-!
  # The saved words of the RV64 CHECKSIG opcode

  The opcode keeps its link, its engine, the key slice and the length of the
  signature in its frame during the check.

  Checked claims:
  * The words survive every step that spares their bytes.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The saved words of the frame at the given base. -/
structure Slots (sp : Word) (c : Call) (keyLen sigLen : Nat) (m : Memory) : Prop where
  /-- The return link of the opcode. -/
  link : readLE m sp 8 = c.back
  /-- The length of the signature. -/
  size : readLE m (sp + 360) 8 = word sigLen
  /-- The key slice. -/
  keyAt : readLE m (sp + 424) 8 = c.slices.key ∧ readLE m (sp + 368) 8 = word keyLen ∧
    readLE m (sp + 400) 8 = word c.slices.keyCap
  /-- The return link in the caller's frame. -/
  outer : readLE m (sp + 1056) 8 = c.outer
  /-- The engine. -/
  engine : readLE m (sp + 1096) 8 = c.vm

/-- The offsets of the saved words. -/
def offsets : List Nat := [0, 360, 368, 400, 424, 1056, 1096]

/-- A step spares the saved words. -/
def Quiet (sp : Word) (m heap : Memory) : Prop :=
  ∀ off ∈ offsets, ∀ i < 8, heap (sp + word (off + i)) = m (sp + word (off + i))

variable {sp : Word} {c : Call} {keyLen sigLen : Nat} {m heap out : Memory}

/-- Two steps in a row. -/
theorem Quiet.trans (h : Quiet sp m heap) (l : Quiet sp heap out) : Quiet sp m out :=
  fun off mem i hi => (l off mem i hi).trans (h off mem i hi)

/-- A saved word keeps its value. -/
theorem Quiet.read (h : Quiet sp m heap) {off : Nat} (mem : off ∈ offsets) :
    readLE heap (sp + word off) 8 = readLE m (sp + word off) 8 := by
  have eq := read_copied (dst := sp + word off) (src := sp + word off) (size := 8)
    (off := 0) (n := 8) (m := m) (heap := heap) (fun i hi => by
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
      exact h off mem i hi) (by decide)
  simpa [word] using eq

/-- The saved words survive a quiet step. -/
theorem Slots.after (slots : Slots sp c keyLen sigLen m) (quiet : Quiet sp m heap) :
    Slots sp c keyLen sigLen heap where
  link := by
    have eq := quiet.read (off := 0) (by decide)
    rw [show sp + word 0 = sp from BitVec.add_zero _] at eq
    exact eq.trans slots.link
  size := (quiet.read (off := 360) (by decide)).trans slots.size
  keyAt := ⟨(quiet.read (off := 424) (by decide)).trans slots.keyAt.1,
    (quiet.read (off := 368) (by decide)).trans slots.keyAt.2.1,
    (quiet.read (off := 400) (by decide)).trans slots.keyAt.2.2⟩
  outer := (quiet.read (off := 1056) (by decide)).trans slots.outer
  engine := (quiet.read (off := 1096) (by decide)).trans slots.engine

end BtcLean.Impl.ISA.RV64.OpCheckSig
