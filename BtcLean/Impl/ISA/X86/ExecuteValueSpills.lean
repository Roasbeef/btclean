import BtcLean.Impl.ISA.X86.ExecuteValueStart

/-!
  # The x86-64 encoding-check arguments

  Checked claims:
  * The parser spills the actual receiver, offset, key and signature
    words before reading the flags and final signature byte.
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

/-- The parser records the offset excluding the hash type and the actual
slice words for use after each encoding check. -/
def valueSpills (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let a := storeLE 8 (storeLE 8 m (sp + 192) (r 9)) (sp + 96) (r 2)
  let b := storeLE 8 (storeLE 8 a (sp + 184) (r 8)) (sp + 168) (r 7)
  let c := storeLE 8 (storeLE 8 b (sp + 152) (r 3)) (sp + 160) (r 1)
  storeLE 8 c (sp + 144) (r 0)

/-- The seven linked spills preserve all registers and reach the flag load. -/
theorem saveValues
    (mapped : Mapped btcdAMD64ParseBaseSigAndPubkeyBase btcdAMD64ParseBaseSigAndPubkey m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey.size)
    (write : UserSpan p.writable sp 200) (top : r 4 = sp + 56) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigAndPubkeyBase + 41, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 82 ∧
      t.regs = r ∧ t.fsBase = fs ∧ t.mem = valueSpills m sp r) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have h1 := mapped.afterStore 8 (r 9) (safe.storeField 192 8 (by decide))
  x86_block h1
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have h2 := h1.afterStore 8 (r 2) (safe.storeField 96 8 (by decide))
  x86_block h2
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have h3 := h2.afterStore 8 (r 8) (safe.storeField 184 8 (by decide))
  x86_block h3
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have h4 := h3.afterStore 8 (r 7) (safe.storeField 168 8 (by decide))
  x86_block h4
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have h5 := h4.afterStore 8 (r 3) (safe.storeField 152 8 (by decide))
  x86_block h5
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have h6 := h5.afterStore 8 (r 1) (safe.storeField 160 8 (by decide))
  x86_block h6
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
