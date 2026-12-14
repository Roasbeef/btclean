import BtcLean.Impl.ISA.X86.ExecuteVerifierBlank

/-!
  # The two x86-64 result destinations

  Checked claims:
  * Success uses R9 and failure uses RDX. The frame-relative address
    and the full 112-byte result buffer agree across the two branches.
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

/-- The two linked LEAs select the same result area before clearing it. -/
theorem pointResult (ok : Bool)
    (code : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (top : r 4 = sp + 8) :
    CheckedArrives p
      ⟨btcdAMD64ParseBaseSigVerifierBase + (if ok then 252 else 423), r, f, m, fs⟩
      (fun t => t.pc = btcdAMD64ParseBaseSigVerifierBase + word (if ok then 257 else 428) ∧
        t.regs = put r (if ok then 9 else 2) (sp + 80) ∧ t.mem = m ∧ t.fsBase = fs) := by
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · x86_block code 428
    simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
  x86_block code 257
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

/-- Both pinned store ranges have the advertised size and addressing registers. -/
theorem resultCode (ok : Bool) :
    (if ok then successStores.val else recordCode) =
      ISA.region btcdAMD64ParseBaseSigVerifier (if ok then 257 else 428) 34 := by
  cases ok
  · exact (isa_region btcdAMD64ParseBaseSigVerifier 428 34).property
  exact successStores.property

end BtcLean.Impl.ISA.X86.Execute
