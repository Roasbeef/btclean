import BtcLean.Impl.ISA.RV64.ExecuteWireDigestRun
import BtcLean.Impl.ISA.RV64.SegwitStores

/-!
  # The copy of the single output hash on RV64

  DoubleHashRaw leaves its result in the frame of the serializer. A loop with
  eight loads and stores moves it to a new object.

  Checked claims:
  * The loop copies the 32 bytes in their order and keeps the frame.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (DigestMoves transferByte)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g tab d o site src dst : Word} {depth i : Nat}
  {I : Word → Prop} {start first m : Memory} {l : Fields} {cost : Nat} {msg : List UInt8}
  {r : Nat → Word}

private def singleSite := isa_region btcdRV64WitnessSignatureHashFunc 1010 72

/-- The loop that copies the hash of one output. -/
def singleBytes := singleSite.val

/-- The eight linked copy pairs preserve the registers needed by the loop. -/
private theorem singleEight (mapped : Mapped site singleBytes m)
    (ex : TextAccess p site singleBytes.size)
    (safe : DisjointRead (r 11) 8 site singleBytes.size)
    (read : Span p.readable (r 7) 8) (write : Span p.writable (r 11) 8)
    (gap : DisjointRead (r 11) 8 (r 7) 8) :
    CheckedArrives p ⟨site + 0, r, m⟩ (fun t =>
      t.pc = site + 64 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ t.regs 11 = r 11 ∧
      Prefix m t.mem (r 7) (r 11) 8 8) := by
  have initial : Prefix m m (r 7) (r 11) 8 0 := Core.Copy.start
  rv_block mapped
  rw [← BitVec.add_zero (r 7), ← BitVec.add_zero (r 11)]
  apply transferByte mapped safe read write gap initial (by decide) (by decide)
  intro mem image copied
  simp only [BitVec.add_zero]
  iterate 7
    rv_block image
    apply transferByte mapped safe read write gap copied (by decide) (by decide)
    intro mem image copied
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, copied⟩

/-- The end of each round moves both pointers. -/
private theorem singleNext (mapped : Mapped site singleBytes m)
    (ex : TextAccess p site singleBytes.size)
    (bound : i < 4) (stop : r 6 = src + word 32)
    (source : r 7 = src + word (8 * i)) (dest : r 11 = dst + word (8 * i)) :
    CheckedArrives p ⟨site + 64, r, m⟩ (fun t =>
      t.pc = (if i + 1 < 4 then site else site + 72) ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 6 = r 6 ∧
      t.regs 7 = src + word (8 * (i + 1)) ∧ t.regs 11 = dst + word (8 * (i + 1)) ∧
      t.mem = m) := by
  rv_block mapped
  have inc : word (8 * i) + 8 = word (8 * (i + 1)) := by
    rw [Nat.mul_succ, word, word, BitVec.ofNat_add]
    rfl
  simp only [stop, source, dest, BitVec.add_assoc, inc]
  refine ⟨_, .refl, ?_, rfl, rfl, stop, rfl, rfl, rfl⟩
  have eq := Core.Copy.ptr_eq src (n := 32) (i := 8 * (i + 1)) (by decide) (by omega)
  simp only [bne_iff_ne, Ne, eq]
  by_cases small : i + 1 < 4
  · rw [ite_eq_left small, ite_eq_left (by omega)]
    change site + (0 : Word) = site
    exact BitVec.add_zero site
  rw [ite_eq_right small, ite_eq_right (by omega)]
  rfl

/-- The serializer copies the result of DoubleHashRaw to its new object. -/
theorem copySingle (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) (cellAt : readLE m (sp + 192) 8 = o)
    (own : GoOwned p H ⟨sp, depth, 224⟩ I o 32 m) :
    CheckedArrives p ⟨here + 1000, r, m⟩ (fun u =>
      u.pc = here + 1082 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧
        Prefix m u.mem (sp + 8) o 32 32) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  have fits : 1010 + 72 ≤ btcdRV64WitnessSignatureHashFunc.size := by decide
  have eq : singleBytes = ISA.region btcdRV64WitnessSignatureHashFunc 1010 72 := singleSite.property
  have start' : CheckedArrives p ⟨here + 1000, r, m⟩ (fun u => u.pc = here + word 1010 ∧
      u.regs 2 = sp ∧ u.regs 27 = g ∧ u.regs 6 = sp + 8 + word 32 ∧ u.regs 7 = sp + 8 ∧
      u.regs 11 = o ∧ u.mem = m) := by
    rv_block text 1010
    simp only [stack, cellAt]
    exact ⟨h.get (by decide), _, .refl, rfl, stack, thread, rfl, rfl, rfl, rfl⟩
  obtain ⟨u, path, upc, u2, u27, u6, u7, u11, um⟩ := start'
  have loops : DigestMoves (here + word 1010) singleBytes 7 11 := ⟨singleEight, singleNext⟩
  have apart := codeAway own.write ex.2
  obtain ⟨t, more, tpc, t2, t27, copied⟩ := loops.run (s := u) (src := sp + 8) (dst := o)
    (by rw [eq, um]; exact region_mapped text 1010 72)
    (by rw [eq]; exact ⟨by decide, region_span ex.2 fits⟩)
    (by rw [eq]; exact region_apart apart fits)
    (h.frame.held.high h.frame.held.read (off := 8) (by decide : 8 + 32 ≤ 224)) own.write
    (own.frame h.frame (off := 8) (l := 32) (by decide : 8 + 32 ≤ 224)).flip upc u6 u7 u11
  exact ⟨t, path.trans more, tpc.trans (by decide), t2.trans u2, t27.trans u27,
    by rwa [um] at copied⟩

end BtcLean.Impl.ISA.RV64.Segwit
