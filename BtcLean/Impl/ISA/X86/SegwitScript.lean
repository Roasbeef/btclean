import BtcLean.Impl.ISA.X86.SegwitCalls
import BtcLean.Impl.ISA.X86.SegwitPrologue

/-!
  # The script code calls of the btcd BIP143 serializer on x86-64

  A script code that is no P2WPKH program goes to WriteVarBytes. For a P2WPKH
  program the serializer writes the hash in the program, and it checks the
  form of the program again before this.

  Checked claims:
  * Both blocks pass the stated slice and their own return address.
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
  {script size cap : Word}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The raw script code. -/
theorem sendScript (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 980) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d)
    (capAt : readLE s.mem (sp + 72) 8 = cap) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64WriteVarBytesBase (here + 1008) sp g s.mem u ∧ u.regs 0 = tab ∧
        u.regs 3 = d ∧ u.regs 1 = 0 ∧ u.regs 7 = s.regs 7 ∧ u.regs 6 = s.regs 6 ∧
        u.regs 8 = cap) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, capAt]
  exact ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    below user h.frame deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, at_.thread, at_.low, at_.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem excess (large : 22 ≤ cap.toNat) : (cap + -2).toNat = cap.toNat - 2 := by
  have bound := cap.isLt
  rw [BitVec.toNat_add, show (-2 : Word).toNat = 2 ^ 64 - 2 by decide]
  omega

/-- The 20-byte hash of the program. -/
theorem sendHash (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 789) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d)
    (sizeAt : readLE s.mem (sp + 64) 8 = 22) (scriptAt : readLE s.mem (sp + 112) 8 = script)
    (capAt : readLE s.mem (sp + 72) 8 = cap) (first : UserSpan p.readable script 1)
    (second : UserSpan p.readable (script + 1) 1) (zero : readLE s.mem script 1 = 0)
    (push : readLE s.mem (script + 1) 1 = 20) (large : 22 ≤ cap.toNat) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 880) sp g s.mem u ∧
      Sends d (script + 2) 20 (cap.toNat - 2) u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, sizeAt]
  refine ⟨h.get user (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, addZero, at_.stack, scriptAt, zero]
  refine ⟨h.get user (by decide), first, ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, push]
  refine ⟨second, ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, at_.stack, capAt]
  refine ⟨h.get user (by decide), ?_⟩
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2]
  exact ⟨h.get user (by decide), (h.method user).1, h.get user (by decide),
    below user h.frame deep, by dsimp only; decide, _, .refl,
    ⟨⟨rfl, rfl, at_.thread, at_.low, at_.high⟩, congrArg (storeLE _ _ _) (by decide)⟩,
    rfl, rfl, rfl, excess large⟩

end BtcLean.Impl.ISA.X86.Segwit
