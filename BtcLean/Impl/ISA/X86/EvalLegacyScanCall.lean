import BtcLean.Impl.ISA.X86.EvalLegacyScanRegs

/-!
  # The two script reader calls

  The first loop keeps the script length in EAX at its head. The
  second reloads the length on each iteration. Neither requests data.

  Checked claims:
  * Both calls use the same inline script end, opcode and iterator
    slots with a null data vector and distinct return addresses.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

variable {ptr tx ctx idx : Word} {n : Nat} {counting : Bool}

/-- Both measured loops call the reader with their original script end
and iterator. Only the pushed return address changes memory. -/
theorem scanCall (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (regs : ScanRegs r sp ptr tx ctx idx counting)
    (len : n = 4 ∨ n = 25) (size : readLE m (ptr + 28) 4 = word n)
    (count : counting = true → r 0 = word n)
    (read : UserSpan p.readable (ptr + 28) 4) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 12176).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + scanHead counting, r, f, m, fs⟩ (fun t =>
      t.pc = base + 12176 ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp - 8) (base + scanLink counting) ∧
      t.regs 4 = sp - 8 ∧ t.regs 7 = sp + 168 ∧ t.regs 2 = sp + 156 ∧
      t.regs 6 = ptr + word n ∧ t.regs 1 = 0 ∧
      t.regs 3 = r 3 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  obtain ⟨top, bp, it, _, _, bx, obj⟩ := regs
  cases counting
  · change r 3 = ptr at bx
    simp only [scanHead, Bool.false_eq_true, ↓reduceIte]
    x86_block code
    simp only [bx, zeroAdd, size, (scriptWord len).1, scriptSmall len, Bool.true_or,
      ↓reduceIte]
    refine ⟨read, ?_⟩
    x86_block code
    simp only [bx, top, bp, it, BitVec.reduceAdd]
    exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
      BitVec.add_comm _ _, rfl, bx, bp, it, rfl, rfl, rfl⟩
  change r 13 = ptr at obj
  simp only [scanHead, ↓reduceIte]
  x86_block code
  simp only [count rfl, obj, zeroAdd, addZero, (scriptWord len).1, scriptSmall len,
    Bool.true_or, ↓reduceIte]
  x86_block code
  simp only [top, bp, it, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, bp, it, obj, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
