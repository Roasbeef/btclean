import BtcLean.Impl.ISA.RV64.SegwitRoutes
import BtcLean.Impl.ISA.RV64.SegwitStores

/-!
  # The script code of the btcd BIP143 serializer on RV64

  A P2WPKH program stands for the script code of the matching P2PKH output.
  The serializer writes that script code from constants and the 20-byte hash.
  Any other script code goes to wire.WriteVarBytes.

  Checked claims:
  * The hash in the middle of the script code is the slice behind the first
    two bytes of the program.
  * The raw script code enters WriteVarBytes with its length and capacity.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g tab d : Word} {depth : Nat} {I : Word → Prop}
  {start first m : Memory} {l : Fields} {cost : Nat} {msg : List UInt8} {r : Nat → Word}
  {script size cap : Word}

/-- The raw script code. -/
theorem sendScript (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d)
    (capAt : readLE m (sp + 88) 8 = cap) :
    CheckedArrives p ⟨here + 770, r, m⟩ (fun u =>
      Enters btcdRV64WriteVarBytesBase (here + 782) sp g m u ∧ u.regs 10 = tab ∧ u.regs 11 = d ∧
        u.regs 12 = 0 ∧ u.regs 13 = r 13 ∧ u.regs 14 = r 14 ∧ u.regs 15 = cap) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, capAt]
  exact ⟨h.get (by decide), h.get (by decide), h.get (by decide), _, .refl,
    ⟨by dsimp only; decide, rfl, stack, thread, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Save the excess of the length over 22. -/
theorem saveExcess (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 478, r, m⟩ (fun u =>
      u.pc = here + 480 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧
      u.mem = storeLE 8 m (sp + 112) (r 5)) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [stack]
  exact ⟨h.grant (by decide), _, .refl, rfl, stack, thread, rfl⟩

private theorem excess (large : 22 ≤ cap.toNat) : (cap + -2).toNat = cap.toNat - 2 := by
  have bound := cap.isLt
  rw [BitVec.toNat_add, show (-2 : Word).toNat = 2 ^ 64 - 2 by decide]
  omega

/-- The 20-byte hash of the program. -/
theorem sendHash (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d)
    (excessAt : readLE m (sp + 112) 8 = 0) (scriptAt : readLE m (sp + 136) 8 = script)
    (capAt : readLE m (sp + 88) 8 = cap) (first : DataAccess p.readable script 1)
    (second : DataAccess p.readable (script + 1) 1) (zero : readLE m script 1 = 0)
    (push : readLE m (script + 1) 1 = 20) (large : 22 ≤ cap.toNat) :
    CheckedArrives p ⟨here + 628, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 690) sp g m u ∧
      Sends d (script + 2) 20 (cap.toNat - 2) u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, excessAt]
  refine ⟨h.get (by decide), ?_⟩
  have next : (if ((0 : Word) != 0) = true then here + 668#64 else here + 634#64) = here + 634#64 :=
    rfl
  rw [next]
  rv_window text ex
  simp only [stack, scriptAt, zero]
  refine ⟨h.get (by decide), first, ?_⟩
  have next : (if ((0 : Word) != 0) = true then here + 668#64 else here + 644#64) = here + 644#64 :=
    rfl
  rw [next]
  rv_window text ex
  simp only [push]
  refine ⟨second, ?_⟩
  have next : (if ((20 : Word) != 20) = true then here + 668#64 else here + 654#64) =
      here + 654#64 := rfl
  rw [next]
  rv_window text ex
  simp only [stack, capAt]
  refine ⟨h.get (by decide), ?_⟩
  rv_window text ex
  simp only [stack, tabAt, sinkAt, h.method.2]
  refine ⟨h.get (by decide), h.method.1, h.get (by decide), _, .refl,
    ⟨by dsimp only; decide, rfl, stack, thread, rfl⟩, rfl, rfl, rfl, ?_⟩
  exact excess large

end BtcLean.Impl.ISA.RV64.Segwit
