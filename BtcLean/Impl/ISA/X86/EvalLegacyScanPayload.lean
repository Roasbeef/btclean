import BtcLean.Impl.ISA.X86.EvalLegacyScanRegs

/-!
  # The final selected script span

  At the end of the second scan the iterator points one byte past
  the script. Neither supported inline program is empty.

  Checked claims:
  * The caller uses the saved original pointer and subtracts it
    from the final iterator to form the exact SHA input length.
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

/-- The nonempty span sends the original pointer and the actual
iterator difference to the SHA writer, with a return at the sequence load. -/
theorem scanPayload (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (regs : ScanRegs r sp ptr tx ctx idx false)
    (len : n = 4 ∨ n = 25) (size : readLE m (ptr + 28) 4 = word n)
    (start : readLE m (sp + 8) 8 = ptr) (stop : readLE m (sp + 168) 8 = ptr + word n)
    (header : UserSpan p.readable (ptr + 28) 4) (read : UserSpan p.readable sp 176)
    (link : UserSpan p.writable (sp - 8) 8) (user : (base + 98272).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 856, r, f, m, fs⟩ (fun t =>
      t.pc = base + 98272 ∧ t.fsBase = fs ∧ t.mem = storeLE 8 m (sp - 8) (base + 903) ∧
      t.regs 4 = sp - 8 ∧ t.regs 7 = ctx ∧ t.regs 6 = ptr ∧ t.regs 2 = word n ∧
      t.regs 3 = ptr ∧ t.regs 13 = ctx ∧ t.regs 14 = idx ∧ t.regs 15 = tx) := by
  obtain ⟨top, _, _, pos, arg, bx, obj⟩ := regs
  change r 3 = ptr at bx
  change r 13 = ctx at obj
  have nonempty : (word n + ptr == ptr) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have bad := congrArg (· - ptr) eq
    rw [BitVec.add_sub_cancel, BitVec.sub_self] at bad
    exact (show word n ≠ 0 by rcases len with rfl | rfl <;> decide) bad
  have dist : ptr + word n - ptr = word n := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  x86_block code
  simp only [bx, zeroAdd, size, (scriptWord len).1, scriptSmall len, Bool.true_or, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨header, ?_⟩
  x86_block code
  simp only [bx, top, zeroAdd, start, nonempty, Bool.false_eq_true, ↓reduceIte]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  x86_block code
  simp only [top, obj, zeroAdd, stop, dist]
  refine ⟨Spend.xSlot read (by decide), link, user, _, .refl, rfl, rfl, rfl, rfl, rfl,
    rfl, ?_, bx, obj, pos, arg⟩
  rcases len with rfl | rfl <;> rfl

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
