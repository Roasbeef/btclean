import BtcLean.Impl.ISA.X86.EvalCheckerKeyTag

/-!
  # Requesting a signature copy on x86-64

  The first input vector supplies the signature length. A positive
  length bounded by the Script item limit passes both branches.
  The checker clears its local header and pushes its own return link.

  Checked claims:
  * The linked call reaches operator new with the original byte count.
  * The cleared header, saved length and link occupy four local words
    and one word below the frame.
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

/-- A zero capacity, the measured length and a zeroed pointer pair
precede the link written by the call at +224. -/
def requestSaves (m : Memory) (sp : Word) (n : Nat) : Memory :=
  let a := storeLE 8 m (sp + 32) 0
  let b := storeLE 8 a (sp + 8) (word n)
  let c := storeLE 8 (storeLE 8 b (sp + 16) 0) (sp + 24) 0
  storeLE 8 c (sp - 8) (coreAMD64CheckECDSASignatureBase + 229)

/-- The signature-copy request reaches the linked allocator with its
actual size, link, base mode and all callee-saved fields intact. -/
theorem signatureRequest {n : Nat}
    (code : Mapped coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable coreAMD64CheckECDSASignatureBase coreAMD64CheckECDSASignature.size)
    (top : r 4 = sp) (bp : r 5 = sp + 208) (aligned : (sp + 16 : Word).toNat % 16 = 0)
    (vec : UserSpan p.readable (r 12) 16)
    (len : readLE m (r 12 + 8) 8 - readLE m (r 12) 8 = word n)
    (pos : 0 < n) (limit : n ≤ 520)
    (read : UserSpan p.readable (sp + 8) 8)
    (write : UserSpan p.writable sp 40) (save : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨coreAMD64CheckECDSASignatureBase + 167, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64OperatorNewBase ∧ t.fsBase = fs ∧ t.mem = requestSaves m sp n ∧
      t.regs 4 = sp - 8 ∧ t.regs 7 = word n ∧ ∀ j, j ∈ [3, 5, 12, 13, 14, 15] →
        t.regs j = r j) := by
  have first : UserSpan p.readable (r 12) 8 := by simpa using vec.field 0 8 (by decide)
  have size : (word n).toNat = n := by rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ne : readLE m (r 12 + 8) 8 ≠ readLE m (r 12) 8 := by
    intro eq
    rw [eq, BitVec.sub_self] at len
    rw [← len] at size
    simp at size
    omega
  have ok : ¬ decide ((word n).toInt < 0) = true := by
    simp [BitVec.toInt, size]
    omega
  x86_block code
  simp only [bp, zeroAdd, addZero, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨vec.field 8 8 (by decide), first, write.field 32 8 (by decide), ?_⟩
  have a := Eval.mapStore (v := 0) code ex (write.field 32 8 (by decide))
  x86_block a
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, len]
  refine ⟨write.field 8 8 (by decide), ?_⟩
  have b := Eval.mapStore (v := word n) a ex (write.field 8 8 (by decide))
  x86_block b
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨write.field 16 16 (by decide), aligned, ?_⟩
  have c := Eval.mapStore (v := 0) (Eval.mapStore (v := 0) b ex (write.field 16 8 (by decide)))
    ex (write.field 24 8 (by decide))
  x86_block c
  rw [ite_eq_right (by simpa only [beq_iff_eq] using ne)]
  x86_block c
  rw [len, ite_eq_right ok]
  x86_block c
  simp only [bp, top, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
    DisjointRead.read_field _ _ _ _ _ _ _ (by decide), Scan.read_eight]
  refine ⟨read, save, show coreAMD64OperatorNewBase.toNat < 2 ^ 47 from by decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end BtcLean.Impl.ISA.X86.Eval.Checker
