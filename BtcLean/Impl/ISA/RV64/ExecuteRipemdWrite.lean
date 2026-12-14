import BtcLean.Impl.ISA.RV64.ExecuteRipemdClear
import BtcLean.Impl.ISA.RipemdState

/-!
  # Initialize the RV64 RIPEMD-160 receiver

  Checked claims:
  * The five linked LUI and ADDIW pairs install the initial
    RIPEMD-160 chaining words, and both counters start at zero.
  * The first call passes the receiver and the original slice to
    the pinned Write method, linking back at Ripemd160 +254.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word}

/-- The five word stores take the low 32 bits of the sign-extended
values in x6. Two doubleword stores clear the length counters. -/
def ripemdInit (m : Memory) (sp : Word) : Memory :=
  let a := storeLE 4 m (sp + 64) 0x67452301
  let b := storeLE 4 a (sp + 68) 0xffffffffefcdab89
  let c := storeLE 4 b (sp + 72) 0xffffffff98badcfe
  let d := storeLE 4 c (sp + 76) 0x10325476
  let e := storeLE 4 d (sp + 80) 0xffffffffc3d2e1f0
  storeLE 8 (storeLE 8 e (sp + 152) 0) (sp + 160) 0

/-- The linked wrapper installs the chaining words and both counters
and calls Write with the original input slice. -/
theorem ripemdWrite (mapped : Mapped btcdRV64Ripemd160Base btcdRV64Ripemd160 m)
    (ex : TextAccess p btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (safe : DisjointRead sp 208 btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (write : Span p.writable sp 208) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (obj : r 5 = sp + 64) :
    CheckedArrives p ⟨btcdRV64Ripemd160Base + 186, r, m⟩ (fun t =>
      t.pc = btcdRV64RipemdWriteBase ∧ t.regs 1 = btcdRV64Ripemd160Base + 254 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = sp + 64 ∧
      t.regs 11 = r 10 ∧ t.regs 12 = r 11 ∧ t.regs 13 = r 12 ∧
      t.mem = ripemdInit m sp) := by
  iterate 7
    rv_block mapped
    rw [top]
    apply ripemdStore mapped safe write aligned (by decide) (by decide) (by decide)
    intro mapped
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, top, rfl, obj, rfl, rfl, rfl, rfl⟩

private theorem lowWord (m : Memory) (a v : Word) :
    readLE (storeLE 4 m a v) a 4 = (v.truncate 32).zeroExtend 64 := by
  have addr (i : Nat) : a + word i - a = word i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

/-- The installed low words and cleared doublewords give exactly
the empty initial state used by the RIPEMD-160 contract. -/
theorem ripemdInitial (m : Memory) (sp : Word) :
    Ripemd.Initial (ripemdInit m sp) (sp + 64) := by
  simp (disch := decide) only [Ripemd.Initial, Ripemd.StateAt, ripemdInit, BitVec.add_assoc,
    BitVec.reduceAdd, DisjointRead.read_field]
  refine ⟨?_, ?_, ?_, ?_, ?_, Scan.read_eight .., Scan.read_eight ..⟩
  all_goals exact lowWord ..

end BtcLean.Impl.ISA.RV64.Execute
