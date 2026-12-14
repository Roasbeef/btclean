import BtcLean.Impl.ISA.X86.ExecuteBaseStart

/-!
  # The x86-64 base verifier's returned record

  Checked claims:
  * Both constructors run the same seven zero-vector stores.
  * No other memory or argument register changes during these stores.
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

private def stores := isa_region btcdAMD64NewBaseSigVerifier 104 34

/-- These are the seven consecutive vector stores at both parser call sites. -/
def recordCode := stores.val

/-- The two store regions agree byte for byte. -/
theorem recordCode_eq :
    recordCode = ISA.region btcdAMD64NewBaseSigVerifier 104 34 ∧
    recordCode = ISA.region btcdAMD64ParseBaseSigVerifier 79 34 :=
  ⟨stores.property, (isa_region btcdAMD64ParseBaseSigVerifier 79 34).property⟩

variable {site : Word}

private theorem clearMapped (mapped : Mapped site recordCode m)
    (safe : DisjointRead sp 112 site recordCode.size) (off : Nat) (fit : off + 16 ≤ 112) :
    Mapped site recordCode (clearPair m sp off) :=
  (mapped.afterStore 8 0 (safe.storeField off 8 (by omega))).afterStore
    8 0 (safe.storeField (off + 8) 8 (by omega))

/-- Each of the seven stores targets its own 16 bytes of the record.
The checked path resumes with every register unchanged. -/
theorem clearRecord (mapped : Mapped site recordCode m)
    (ex : UserSpan p.executable site recordCode.size)
    (resume : (site + 34).toNat < 2 ^ 47)
    (write : UserSpan p.writable sp 112) (dest : r 2 = sp)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨site + 0, r, f, m, fs⟩ (fun t =>
      t.pc = site + 34 ∧ t.regs = r ∧ t.fsBase = fs ∧ Framed m t.mem sp 112) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, dest, lo, hi]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map1 := clearMapped mapped safe 0 (by decide)
  x86_block map1
  simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map2 := clearMapped map1 safe 16 (by decide)
  x86_block map2
  simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map3 := clearMapped map2 safe 32 (by decide)
  x86_block map3
  simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map4 := clearMapped map3 safe 48 (by decide)
  x86_block map4
  simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map5 := clearMapped map4 safe 64 (by decide)
  x86_block map5
  simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have map6 := clearMapped map5 safe 80 (by decide)
  x86_block map6
  simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), resume, _, .refl, rfl, rfl, rfl, ?_⟩
  iterate 14 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.X86.Execute
