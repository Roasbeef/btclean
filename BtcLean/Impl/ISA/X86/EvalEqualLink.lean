import BtcLean.Impl.ISA.X86.EvalEqualOperands

/-!
  # The linked x86-64 memcmp call

  The nonempty common length takes the linked CALL, which pushes
  +18118. The import stub reads its resolved slot after that write.

  Checked claims:
  * The length test reaches memcmp@plt and pushes its exact link.
  * The linked stub follows the mapped slot without any further writes.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}

private def callPiece := isa_region coreAMD64EvalScript 18104 14

/-- The final test and the direct call to the import stub. -/
def invoke := callPiece.val

/-- The fourteen bytes ending at the return link come from EvalScript. -/
theorem invoke_eq : invoke = region coreAMD64EvalScript 18104 14 := callPiece.property

/-- The known nonzero common length reaches the import stub with
the same arguments and a return slot immediately below RSP. -/
theorem call (mapped : Mapped (coreAMD64EvalScriptBase + 18104) invoke m)
    (ex : UserSpan p.executable (coreAMD64EvalScriptBase + 18104) invoke.size)
    (top : r 4 = sp) (length : r 2 = 20)
    (write : UserSpan p.writable (sp - 8) 8) :
    CheckedArrives p ⟨coreAMD64EvalScriptBase + 18104 + 0, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64MemcmpPLTBase ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs dfSlot = r dfSlot ∧ t.regs 3 = r 3 ∧
      t.regs 14 = r 14 ∧ t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧ t.regs 2 = 20 ∧
      t.mem = storeLE 8 m (sp - 8) (coreAMD64EvalScriptBase + 18118)) := by
  x86_block mapped
  rw [length, ite_eq_right (by decide), ← BitVec.add_assoc coreAMD64EvalScriptBase 18104]
  x86_block mapped
  simp only [top]
  exact ⟨write, show coreAMD64MemcmpPLTBase.toNat < 2 ^ 47 by decide,
    _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, length, rfl⟩

/-- The indirect import jump reads exactly the linked slot and
lands at the resolved canonical address. -/
theorem throughStub (mapped : Mapped coreAMD64MemcmpPLTBase coreAMD64MemcmpPLT m)
    (ex : UserSpan p.executable coreAMD64MemcmpPLTBase coreAMD64MemcmpPLT.size)
    (slot : UserSpan p.readable coreAMD64MemcmpSlot 8)
    (value : readLE m coreAMD64MemcmpSlot 8 = fn) (valid : fn.toNat < 2 ^ 47) :
    CheckedArrives p ⟨coreAMD64MemcmpPLTBase + 0, r, f, m, fs⟩
      (fun t => t = ⟨fn, r, f, m, fs⟩) := by
  x86_block mapped
  change UserSpan p.readable coreAMD64MemcmpSlot 8 ∧
    CheckedArrives p ⟨readLE m coreAMD64MemcmpSlot 8, r, f, m, fs⟩ _
  rw [value]
  exact ⟨slot, valid, _, .refl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
