import BtcLean.Impl.ISA.X86.EvalCheckerSigRequest

/-!
  # Core's x86-64 signature check with equal vector bounds

  Checked claims:
  * The method takes the false branch for an empty signature without requesting a copy.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs obj : Word}

open BtcLean.Impl.ISA.TokenizerImages

/-- The checker initializes its local signature copy even when its
two input bounds are equal. -/
def emptySaves (m : Memory) (sp : Word) : Memory :=
  let a := storeLE 8 m (sp + 32) 0
  let b := storeLE 8 a (sp + 8) 0
  let c := storeLE 8 (storeLE 8 b (sp + 16) 0) (sp + 24) 0
  storeLE 8 (storeLE 8 c (sp + 32) 0) (sp + 24) 0

/-- With equal bounds the checker leaves the signature temporary
empty and takes the common false branch without calling an allocator. -/
theorem emptySignature
    (code : Mapped coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature.size)
    (top : r 4 = sp) (bp : r 5 = sp + 208) (aligned : (sp + 16 : Word).toNat % 16 = 0)
    (vec : UserSpan p.readable (r 12) 16)
    (eq : readLE m (r 12 + 8) 8 = readLE m (r 12) 8)
    (write : UserSpan p.writable sp 40) :
    CheckedArrives p ⟨coreAMD64CheckECDSASignatureBase + 167, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64CheckECDSASignatureBase + 461 ∧ t.fsBase = fs ∧
      t.mem = emptySaves m sp ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 208 ∧ t.regs 0 = 0) := by
  have first : UserSpan p.readable (r 12) 8 := by simpa using vec.field 0 8 (by decide)
  have len : readLE m (r 12 + 8) 8 - readLE m (r 12) 8 = 0 := by
    rw [eq, BitVec.sub_self]
    rfl
  x86_block code
  simp only [bp, zeroAdd, addZero, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨vec.field 8 8 (by decide), first, write.field 32 8 (by decide), ?_⟩
  have a := Eval.mapStore (v := 0) code ex (write.field 32 8 (by decide))
  x86_block a
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, len]
  refine ⟨write.field 8 8 (by decide), ?_⟩
  have b := Eval.mapStore (v := 0) a ex (write.field 8 8 (by decide))
  x86_block b
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨write.field 16 16 (by decide), aligned, ?_⟩
  have c := Eval.mapStore (v := 0) (Eval.mapStore (v := 0) b ex (write.field 16 8 (by decide)))
    ex (write.field 24 8 (by decide))
  x86_block c
  rw [ite_eq_left (by simpa only [beq_iff_eq] using eq)]
  x86_block c
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨write.field 32 8 (by decide), ?_⟩
  have d := Eval.mapStore (v := 0) c ex (write.field 32 8 (by decide))
  x86_block d
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨write.field 24 8 (by decide), ?_⟩
  have e := Eval.mapStore (v := 0) d ex (write.field 24 8 (by decide))
  x86_block e
  exact ⟨(ex.2 461 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top, bp, rfl⟩

/-- The zero-length path writes only bytes 8 through 39 of the
local frame. The original guard and register saves are outside it. -/
theorem emptySaves_frame (m : Memory) (sp : Word) :
    Scan.Framed m (emptySaves m sp) (sp + 8) 32 := by
  unfold emptySaves
  intro a n gap
  have p (i : Nat) (small : i + 8 ≤ 32) :
      DisjointRead (sp + word (8 + i)) 8 a n := by
    simpa [word, BitVec.ofNat_add, BitVec.add_assoc] using gap.storeField i 8 small
  have h8 := p 0 (by decide)
  have h16 := p 8 (by decide)
  have h24 := p 16 (by decide)
  have h32 := p 24 (by decide)
  erw [h24.read_store, h32.read_store, h24.read_store, h16.read_store,
    h8.read_store, h32.read_store]

end BtcLean.Impl.ISA.X86.Eval.Checker
