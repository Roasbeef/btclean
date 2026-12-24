import BtcLean.Impl.ISA.X86.SegwitCalls
import BtcLean.Impl.ISA.X86.SegwitPrologue

/-!
  # The field stores of the btcd BIP143 serializer on x86-64

  The serializer stores each integer into a scratch object before it writes
  the object. These blocks run from the end of one call to the first load of
  the next one.

  Checked claims:
  * The stored word is the loaded field.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g tab d : Word} {depth : Nat} {I : Word → Prop}
  {start first : Memory} {l : Fields} {cost : Nat} {msg : List UInt8} {s : State}
  {o tx row x : Word}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- Save the scratch object. -/
theorem saveScratch (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (at_ : Runs (here + 124) sp g s) :
    CheckedArrives p s (fun u => Runs (here + 132) sp g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = storeLE 8 s.mem (sp + 160) (s.regs 0)) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 132
  simp only [zeroAdd, at_.stack]
  exact ⟨h.grant user (by decide), by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Store the version. -/
theorem storeVersion (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (at_ : Runs (here + 132) sp g s) (txAt : readLE s.mem (sp + 104) 8 = tx)
    (read : UserSpan p.readable tx 4) (own : UserSpan p.writable (s.regs 0) 4) :
    CheckedArrives p s (fun u => Runs (here + 141) sp g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = storeLE 4 s.mem (s.regs 0) (readLE s.mem tx 4)) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 141
  simp only [zeroAdd, addZero, at_.stack, txAt, load32]
  exact ⟨h.get user (by decide), read, own, by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Save the zero hash. -/
theorem saveZero (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (at_ : Runs (here + 191) sp g s) :
    CheckedArrives p s (fun u => Runs (here + 199) sp g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = storeLE 8 s.mem (sp + 152) (s.regs 0)) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 199
  simp only [zeroAdd, at_.stack]
  exact ⟨h.grant user (by decide), by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Store the output index of the signed input. -/
theorem storeVout (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (at_ : Runs (here + 485) sp g s) (rowAt : readLE s.mem (sp + 96) 8 = row)
    (read : UserSpan p.readable (row + 32) 4) (own : UserSpan p.writable (s.regs 0) 4) :
    CheckedArrives p s (fun u => Runs (here + 496) sp g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = storeLE 4 s.mem (s.regs 0) (readLE s.mem (row + 32) 4)) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 496
  simp only [zeroAdd, addZero, at_.stack, rowAt, load32]
  exact ⟨h.get user (by decide), read, own, by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Save the output mode, and the mode with its lowest bit set. -/
theorem storeMode (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (at_ : Runs (here + 1008) sp g s) (typeAt : readLE s.mem (sp + 52) 4 = x) :
    CheckedArrives p s (fun u => Runs (here + 1026) sp g u ∧
      u.mem = storeLE 4 (storeLE 4 s.mem (sp + 60) (x &&& 31)) (sp + 56) (x &&& 31 ||| 1)) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, load32]
  rw [typeAt, low5]
  refine ⟨h.get user (by decide), putCode text ex (h.grant user (by decide)) fun text => ?_⟩
  x86_block text 1026
  simp only [zeroAdd, at_.stack, low5_bit]
  exact ⟨h.grant user (by decide), by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Store the amount in the scratch object. -/
theorem storeAmount (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (at_ : Runs (here + 1026) sp g s) (amountAt : readLE s.mem (sp + 88) 8 = x)
    (cellAt : readLE s.mem (sp + 160) 8 = o) (own : UserSpan p.writable o 8) :
    CheckedArrives p s (fun u => Runs (here + 1043) sp g u ∧ u.regs 3 = o ∧
      u.mem = storeLE 8 s.mem o x) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 1043
  simp only [zeroAdd, addZero, at_.stack, amountAt, cellAt]
  exact ⟨h.get user (by decide), h.get user (by decide), own, by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Store the sequence of the signed input in the scratch object. -/
theorem storeSequence (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (at_ : Runs (here + 1073) sp g s) (rowAt : readLE s.mem (sp + 96) 8 = row)
    (cellAt : readLE s.mem (sp + 160) 8 = o) (read : UserSpan p.readable (row + 88) 4)
    (own : UserSpan p.writable o 4) :
    CheckedArrives p s (fun u => Runs (here + 1091) sp g u ∧ u.regs 3 = o ∧
      u.mem = storeLE 4 s.mem o (readLE s.mem (row + 88) 4)) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 1091
  simp only [zeroAdd, addZero, at_.stack, rowAt, cellAt, load32]
  exact ⟨h.get user (by decide), read, h.get user (by decide), own, by dsimp only; decide, _,
    .refl, at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Store the lock time in the scratch object. -/
theorem storeLock (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (at_ : Runs (here + 1389) sp g s) (txAt : readLE s.mem (sp + 104) 8 = tx)
    (cellAt : readLE s.mem (sp + 160) 8 = o) (read : UserSpan p.readable (tx + 56) 4)
    (own : UserSpan p.writable o 4) :
    CheckedArrives p s (fun u => Runs (here + 1407) sp g u ∧ u.regs 3 = o ∧
      u.mem = storeLE 4 s.mem o (readLE s.mem (tx + 56) 4)) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 1407
  simp only [zeroAdd, addZero, at_.stack, txAt, cellAt, load32]
  exact ⟨h.get user (by decide), read, h.get user (by decide), own, by dsimp only; decide, _,
    .refl, at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Store the hash type in the scratch object. -/
theorem storeType (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (at_ : Runs (here + 1439) sp g s) (typeAt : readLE s.mem (sp + 52) 4 = x)
    (cellAt : readLE s.mem (sp + 160) 8 = o) (own : UserSpan p.writable o 4) :
    CheckedArrives p s (fun u => Runs (here + 1454) sp g u ∧ u.regs 3 = o ∧
      u.mem = storeLE 4 s.mem o x) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 1454
  simp only [zeroAdd, addZero, at_.stack, cellAt, load32]
  rw [typeAt]
  exact ⟨h.get user (by decide), h.get user (by decide), own, by dsimp only; decide, _,
    .refl, at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Segwit
