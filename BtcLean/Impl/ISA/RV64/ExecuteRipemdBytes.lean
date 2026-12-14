import BtcLean.Impl.ISA.Core.Copy
import BtcLean.Impl.ISA.RV64.ExecuteShaCall

/-!
  # RV64 byte transfers from SHA-256 to RIPEMD-160

  The copier reads a signed byte and then stores only its low byte.
  This allows the existing byte-prefix proof to handle all possible
  high bits of the incoming digest.

  Checked claims:
  * A signed byte load followed by a byte store preserves the source byte.
  * Eight checked load and store pairs copy one group in the linked loop.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp src dst : Word} {n i : Nat}

/-- Storing the low byte after sign extension has the same effect
as copying the original unsigned byte. -/
theorem signedStore (m : Memory) (src dst : Word) :
    storeLE 1 m dst ((m src).signExtend 64) = storeLE 1 m dst (readLE m src 1) := by
  funext x
  rw [readByte, storeLE, storeLE]
  split
  · rename_i h
    rw [show (x - dst).toNat = 0 by omega]
    simp only [mul_zero, BitVec.ushiftRight_zero, BitVec.truncate_eq_setWidth, Nat.reduceLeDiff,
      BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]
    ext i hi
    simp [BitVec.getLsbD_signExtend, hi]
    omega
  · rfl

/-- A single signed byte load and byte store extend the exact copied
prefix without changing any disjoint mapped text. -/
theorem transferByte {base pc : Word} {code : Array (BitVec 8)} {post : State → Prop}
    (text : Mapped base code m)
    (safe : DisjointRead dst n base code.size)
    (read : Span p.readable src n) (write : Span p.writable dst n)
    (gap : DisjointRead dst n src n) (prior : Prefix m heap src dst n i)
    (size : n < 2 ^ 31) (bound : i < n)
    (next : ∀ nextMem, Mapped base code nextMem →
      Prefix m nextMem src dst n (i + 1) → CheckedArrives p ⟨pc, r, nextMem⟩ post) :
    DataAccess p.readable (src + word i) 1 ∧ DataAccess p.writable (dst + word i) 1 ∧
    CheckedArrives p ⟨pc, r,
      storeLE 1 heap (dst + word i) ((heap (src + word i)).signExtend 64)⟩ post := by
  have copied := prior.advance gap size bound
  rw [signedStore]
  exact ⟨⟨Nat.mod_one _, read.field i 1 bound⟩, ⟨Nat.mod_one _, write.field i 1 bound⟩,
    next _ (copied.1.mapped safe text) copied⟩

/-- The eight linked copy pairs preserve the registers needed by the loop. -/
theorem ripemdEight (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size)
    (safe : DisjointRead (r 10) 8 btcdRV64Hash160Base btcdRV64Hash160.size)
    (read : Span p.readable (r 7) 8) (write : Span p.writable (r 10) 8)
    (gap : DisjointRead (r 10) 8 (r 7) 8) :
    CheckedArrives p ⟨btcdRV64Hash160Base + 138, r, m⟩ (fun t =>
      t.pc = btcdRV64Hash160Base + 202 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ t.regs 10 = r 10 ∧
      Prefix m t.mem (r 7) (r 10) 8 8) := by
  have initial : Prefix m m (r 7) (r 10) 8 0 := Core.Copy.start
  rv_block mapped
  rw [← BitVec.add_zero (r 7), ← BitVec.add_zero (r 10)]
  apply transferByte mapped safe read write gap initial (by decide) (by decide)
  intro mem image copied
  simp only [BitVec.add_zero]
  iterate 7
    rv_block image
    apply transferByte mapped safe read write gap copied (by decide) (by decide)
    intro mem image copied
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, copied⟩

end BtcLean.Impl.ISA.RV64.Execute
