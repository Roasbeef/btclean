import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.RV64.ByteLoop
import BtcLean.Impl.ISA.RV64.ExecuteRipemdBytes

/-!
  # The unrolled copies of the Go compiler on RV64

  The compiler copies an array of 20 bytes without a loop, one byte at a time.
  The code depends only on the two registers.

  An array of 32 bytes goes through a loop over words.

  Checked claims:
  * Such a block copies the 20 bytes and changes nothing else but register 5.
  * The loop copies the 32 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.ByteCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.RV64.Execute (transferByte)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The copy with its source in register 7 and its destination in register 6. -/
def fromHigh : Array (BitVec 8) := #[
    0x83#8, 0x82#8, 0x03#8, 0x00#8, 0x23#8, 0x00#8, 0x53#8, 0x00#8, 0x83#8, 0x82#8, 0x13#8, 0x00#8,
    0xa3#8, 0x00#8, 0x53#8, 0x00#8, 0x83#8, 0x82#8, 0x23#8, 0x00#8, 0x23#8, 0x01#8, 0x53#8, 0x00#8,
    0x83#8, 0x82#8, 0x33#8, 0x00#8, 0xa3#8, 0x01#8, 0x53#8, 0x00#8, 0x83#8, 0x82#8, 0x43#8, 0x00#8,
    0x23#8, 0x02#8, 0x53#8, 0x00#8, 0x83#8, 0x82#8, 0x53#8, 0x00#8, 0xa3#8, 0x02#8, 0x53#8, 0x00#8,
    0x83#8, 0x82#8, 0x63#8, 0x00#8, 0x23#8, 0x03#8, 0x53#8, 0x00#8, 0x83#8, 0x82#8, 0x73#8, 0x00#8,
    0xa3#8, 0x03#8, 0x53#8, 0x00#8, 0x83#8, 0x82#8, 0x83#8, 0x00#8, 0x23#8, 0x04#8, 0x53#8, 0x00#8,
    0x83#8, 0x82#8, 0x93#8, 0x00#8, 0xa3#8, 0x04#8, 0x53#8, 0x00#8, 0x83#8, 0x82#8, 0xa3#8, 0x00#8,
    0x23#8, 0x05#8, 0x53#8, 0x00#8, 0x83#8, 0x82#8, 0xb3#8, 0x00#8, 0xa3#8, 0x05#8, 0x53#8, 0x00#8,
    0x83#8, 0x82#8, 0xc3#8, 0x00#8, 0x23#8, 0x06#8, 0x53#8, 0x00#8, 0x83#8, 0x82#8, 0xd3#8, 0x00#8,
    0xa3#8, 0x06#8, 0x53#8, 0x00#8, 0x83#8, 0x82#8, 0xe3#8, 0x00#8, 0x23#8, 0x07#8, 0x53#8, 0x00#8,
    0x83#8, 0x82#8, 0xf3#8, 0x00#8, 0xa3#8, 0x07#8, 0x53#8, 0x00#8, 0x83#8, 0x82#8, 0x03#8, 0x01#8,
    0x23#8, 0x08#8, 0x53#8, 0x00#8, 0x83#8, 0x82#8, 0x13#8, 0x01#8, 0xa3#8, 0x08#8, 0x53#8, 0x00#8,
    0x83#8, 0x82#8, 0x23#8, 0x01#8, 0x23#8, 0x09#8, 0x53#8, 0x00#8, 0x83#8, 0x82#8, 0x33#8, 0x01#8,
    0xa3#8, 0x09#8, 0x53#8, 0x00#8]

/-- The copy with its source in register 6 and its destination in register 7. -/
def fromLow : Array (BitVec 8) := #[
    0x83#8, 0x02#8, 0x03#8, 0x00#8, 0x23#8, 0x80#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x13#8, 0x00#8,
    0xa3#8, 0x80#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x23#8, 0x00#8, 0x23#8, 0x81#8, 0x53#8, 0x00#8,
    0x83#8, 0x02#8, 0x33#8, 0x00#8, 0xa3#8, 0x81#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x43#8, 0x00#8,
    0x23#8, 0x82#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x53#8, 0x00#8, 0xa3#8, 0x82#8, 0x53#8, 0x00#8,
    0x83#8, 0x02#8, 0x63#8, 0x00#8, 0x23#8, 0x83#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x73#8, 0x00#8,
    0xa3#8, 0x83#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x83#8, 0x00#8, 0x23#8, 0x84#8, 0x53#8, 0x00#8,
    0x83#8, 0x02#8, 0x93#8, 0x00#8, 0xa3#8, 0x84#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0xa3#8, 0x00#8,
    0x23#8, 0x85#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0xb3#8, 0x00#8, 0xa3#8, 0x85#8, 0x53#8, 0x00#8,
    0x83#8, 0x02#8, 0xc3#8, 0x00#8, 0x23#8, 0x86#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0xd3#8, 0x00#8,
    0xa3#8, 0x86#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0xe3#8, 0x00#8, 0x23#8, 0x87#8, 0x53#8, 0x00#8,
    0x83#8, 0x02#8, 0xf3#8, 0x00#8, 0xa3#8, 0x87#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x03#8, 0x01#8,
    0x23#8, 0x88#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x13#8, 0x01#8, 0xa3#8, 0x88#8, 0x53#8, 0x00#8,
    0x83#8, 0x02#8, 0x23#8, 0x01#8, 0x23#8, 0x89#8, 0x53#8, 0x00#8, 0x83#8, 0x02#8, 0x33#8, 0x01#8,
    0xa3#8, 0x89#8, 0x53#8, 0x00#8]

variable {p : Permissions} {m : Memory} {r : Nat → Word} {b : Word}

private theorem from_pc {pc q : Word} {post : State → Prop} (same : q = pc)
    (run : CheckedArrives p ⟨pc, r, m⟩ post) : CheckedArrives p ⟨q, r, m⟩ post := same ▸ run

set_option hygiene false in
-- Split the repeated copy proof to keep elaboration memory bounded.
local macro "copy_twenty " src:term:max dst:term:max : tactic => `(tactic| (
  have initial : Prefix m m $src $dst 20 0 := Core.Copy.start
  refine from_pc (BitVec.add_zero b).symm ?_
  rv_window text ex
  rw [← BitVec.add_zero $src, ← BitVec.add_zero $dst]
  apply transferByte text safe read write gap initial (by decide) (by decide)
  intro mem image copied
  simp only [BitVec.add_zero]
  iterate 9
    rv_window image ex
    apply transferByte text safe read write gap copied (by decide) (by decide)
    intro mem image copied
  as_aux_lemma =>
    iterate 10
      rv_window image ex
      apply transferByte text safe read write gap copied (by decide) (by decide)
      intro mem image copied
    exact ⟨_, .refl, rfl, fun k a => by simp [put_apply, a], copied⟩))

/-- The copy from register 7 to register 6. -/
theorem copyHigh (text : Mapped b fromHigh m) (ex : TextAccess p b fromHigh.size)
    (safe : DisjointRead (r 6) 20 b fromHigh.size) (read : Span p.readable (r 7) 20)
    (write : Span p.writable (r 6) 20) (gap : DisjointRead (r 6) 20 (r 7) 20) :
    CheckedArrives p ⟨b, r, m⟩ fun t => t.pc = b + 160 ∧ (∀ i, i ≠ 5 → t.regs i = r i) ∧
      Prefix m t.mem (r 7) (r 6) 20 20 := by
  copy_twenty (r 7) (r 6)

/-- The copy from register 6 to register 7. -/
theorem copyLow (text : Mapped b fromLow m) (ex : TextAccess p b fromLow.size)
    (safe : DisjointRead (r 7) 20 b fromLow.size) (read : Span p.readable (r 6) 20)
    (write : Span p.writable (r 7) 20) (gap : DisjointRead (r 7) 20 (r 6) 20) :
    CheckedArrives p ⟨b, r, m⟩ fun t => t.pc = b + 160 ∧ (∀ i, i ≠ 5 → t.regs i = r i) ∧
      Prefix m t.mem (r 6) (r 7) 20 20 := by
  copy_twenty (r 6) (r 7)

/-- A byte of a loaded word. -/
private theorem byte (a : Word) (k : Nat) (hk : k < 8) :
    ((readLE m a 8) >>> (8 * k)).truncate 8 = m (a + word k) := by
  simp only [readLE, word]
  interval_cases k <;> bv_decide

/-- The four words of a source make a copy of its 32 bytes. -/
theorem copied_words {src dst : Word} :
    Prefix m (ByteLoop.store4 m dst fun i => readLE m (src + word (8 * i)) 8) src dst 32 32 := by
  constructor
  · intro a n far
    have part (o : Nat) (fits : o + 8 ≤ 32) (q : Memory) (v : Word) :
        readLE (storeLE 8 q (dst + BitVec.ofNat 64 o) v) a n = readLE q a n :=
      (far.storeField o 8 fits).read_store q v
    have low := part 0 (by decide)
    rw [show dst + BitVec.ofNat 64 0 = dst from BitVec.add_zero _] at low
    exact (part 24 (by decide) _ _).trans ((part 16 (by decide) _ _).trans
      ((part 8 (by decide) _ _).trans (low _ _)))
  intro j small
  have place (o : Nat) (fits : o < 32) : (dst + word j - (dst + word o)).toNat =
      if o ≤ j then j - o else 2 ^ 64 + j - o := by
    rw [← BitVec.sub_sub, BitVec.add_comm dst, BitVec.add_sub_cancel, word, word, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    split <;> omega
  have p0 := place 0 (by decide)
  rw [show dst + word 0 = dst from BitVec.add_zero _] at p0
  have p1 : (dst + word j - (dst + 8)).toNat = _ := place 8 (by decide)
  have p2 : (dst + word j - (dst + 16)).toNat = _ := place 16 (by decide)
  have p3 : (dst + word j - (dst + 24)).toNat = _ := place 24 (by decide)
  have sum (o k : Nat) : src + word o + word k = src + word (o + k) := by
    rw [BitVec.add_assoc]
    exact congrArg (src + ·) (BitVec.ofNat_add _ _).symm
  simp only [ByteLoop.store4, storeLE, p0, p1, p2, p3]
  by_cases h3 : 24 ≤ j
  · rw [ite_eq_left h3, ite_eq_left (by omega : j - 24 < 8), byte _ _ (by omega), sum]
    congr 3
    omega
  rw [ite_eq_right h3, ite_eq_right (by omega : ¬2 ^ 64 + j - 24 < 8)]
  by_cases h2 : 16 ≤ j
  · rw [ite_eq_left h2, ite_eq_left (by omega : j - 16 < 8), byte _ _ (by omega), sum]
    congr 3
    omega
  rw [ite_eq_right h2, ite_eq_right (by omega : ¬2 ^ 64 + j - 16 < 8)]
  by_cases h1 : 8 ≤ j
  · rw [ite_eq_left h1, ite_eq_left (by omega : j - 8 < 8), byte _ _ (by omega), sum]
    congr 3
    omega
  rw [ite_eq_right h1, ite_eq_right (by omega : ¬2 ^ 64 + j - 8 < 8), ite_eq_left (Nat.zero_le j),
    ite_eq_left (by omega : j - 0 < 8), byte _ _ (by omega), sum]
  congr 3
  omega

/-- The copy loop from register 8 to register 7. -/
theorem copyWords (text : Mapped b ByteLoop.fromLocal m)
    (ex : TextAccess p b ByteLoop.fromLocal.size) (stop : r 6 = r 8 + 32)
    (read : Span p.readable (r 8) 32) (write : Span p.writable (r 7) 32)
    (gap : DisjointRead (r 7) 32 (r 8) 32) :
    CheckedArrives p ⟨b, r, m⟩ fun t => t.pc = b + 72 ∧
      (∀ i, i ≠ 5 → i ≠ 8 → i ≠ 7 → t.regs i = r i) ∧ Prefix m t.mem (r 8) (r 7) 32 32 := by
  obtain ⟨t, path, pc, same, mem⟩ :=
    (ByteLoop.roundLocal ex).loop ex text stop gap read write (by decide)
  exact ⟨t, path, pc, same, mem ▸ copied_words⟩

end BtcLean.Impl.ISA.RV64.ByteCopy
