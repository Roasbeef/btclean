import BtcLean.Impl.ISA.X86.ExecuteVerifierWrite

/-!
  # The x86-64 verifier's signature fields

  Checked claims:
  * The full signature and its prefix share one pointer and capacity.
    The script header and hash method occupy separate fields.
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

/-- The signature prefix shares the original pointer and capacity. -/
def prefixFields (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let a := storeLE 8 m (sp + 112) (readLE m (sp + 216) 8)
  let b := storeLE 8 a (sp + 120) (r 10)
  storeLE 8 b (sp + 128) (r 8)

/-- The four-byte method follows the selected script. The final
three stores install the full signature, including its method byte. -/
def lastFields (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let a := storeLE 8 m (sp + 160) (r 2)
  let b := storeLE 8 a (sp + 168) (r 7)
  let c := storeLE 8 b (sp + 176) (r 11)
  let d := storeLE 4 c (sp + 184) (r 0)
  let e := storeLE 8 d (sp + 88) (r 1)
  let f := storeLE 8 e (sp + 96) (r 6)
  storeLE 8 f (sp + 104) (r 8)

/-- The checked loads and stores prepare the prefix and keep its
original data pointer for the full signature. -/
theorem writePrefix
    (code : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (top : r 4 = sp + 8) (read : UserSpan p.readable sp 248)
    (write : UserSpan p.writable sp 192) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigVerifierBase + 344, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigVerifierBase + 367 ∧ t.fsBase = fs ∧
      t.mem = prefixFields m sp r ∧ t.regs = put r 1 (readLE m (sp + 216) 8)) := by
  have safe := missesText write ex
  have initial : Framed m m sp 192 := fun _ _ _ => rfl
  x86_block code
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  x86_result_field code safe
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  x86_result_field code safe
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl⟩

/-- The remaining seven stores write the active script, hash method
and full signature into their measured record offsets. -/
theorem writeLast
    (code : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (top : r 4 = sp + 8) (write : UserSpan p.writable sp 192) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigVerifierBase + 367, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigVerifierBase + 413 ∧ t.fsBase = fs ∧
      t.mem = lastFields m sp r ∧ t.regs = r) := by
  have safe := missesText write ex
  have initial : Framed m m sp 192 := fun _ _ _ => rfl
  x86_block code
  iterate 6
    simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    x86_result_field code safe
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
