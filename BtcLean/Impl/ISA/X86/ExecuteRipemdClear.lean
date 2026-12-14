import BtcLean.Impl.ISA.X86.ExecuteRipemdStart

/-!
  # The x86-64 RIPEMD-160 digest buffer

  Checked claims:
  * The wrapper uses seven vector stores to clear 104 bytes,
    overlapping the last eight bytes of the sixth store.
  * The argument slice and the saved caller registers stay intact.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The memory effect of clearing both halves of an XMM-sized field. -/
def clearPair (m : Memory) (sp : Word) (off : Nat) : Memory :=
  storeLE 8 (storeLE 8 m (sp + word off) 0) (sp + word (off + 8)) 0

private theorem clearMapped {a : Word} {bytes : Array (BitVec 8)} (mapped : Mapped a bytes m)
    (safe : DisjointRead sp 216 a bytes.size) (off : Nat) (fit : off + 16 ≤ 216) :
    Mapped a bytes (clearPair m sp off) :=
  (mapped.afterStore 8 0 (safe.storeField off 8 (by omega))).afterStore
    8 0 (safe.storeField (off + 8) 8 (by omega))

/-- The seven stores cover the digest and no other fields. -/
def ripemdClear (m : Memory) (sp : Word) : Memory :=
  let a := clearPair (clearPair m sp 64) sp 80
  let b := clearPair (clearPair a sp 96) sp 112
  let c := clearPair (clearPair b sp 128) sp 144
  clearPair c sp 152

/-- All seven linked MOVUPS stores use the zero vector. The final
store ends immediately before the saved base pointer. -/
theorem ripemdBuffer (mapped : Mapped btcdAMD64Ripemd160Base btcdAMD64Ripemd160 m)
    (ex : UserSpan p.executable btcdAMD64Ripemd160Base btcdAMD64Ripemd160.size)
    (write : UserSpan p.writable sp 216)
    (top : r 4 = sp + 8) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64Ripemd160Base + 51, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64Ripemd160Base + 91 ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧
      t.regs 2 = sp + 64 ∧ t.mem = ripemdClear m sp) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map1 := clearMapped mapped safe 64 (by decide)
  x86_block map1
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map2 := clearMapped map1 safe 80 (by decide)
  x86_block map2
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map3 := clearMapped map2 safe 96 (by decide)
  x86_block map3
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map4 := clearMapped map3 safe 112 (by decide)
  x86_block map4
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map5 := clearMapped map4 safe 128 (by decide)
  x86_block map5
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map6 := clearMapped map5 safe 144 (by decide)
  x86_block map6
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
    rfl, top, rfl, rfl, rfl, lo, hi, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
