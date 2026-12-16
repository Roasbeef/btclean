import BtcLean.Impl.ISA.X86.EvalLegacyInputSetup

/-!
  # The CTxIn stride and first outpoint write

  Each iteration starts with the vector base in RAX. Two scaled
  additions and a final scale locate the outpoint's first byte.
  The caller saves the offset for its later sequence write.

  Checked claims:
  * The caller passes the exact 32-byte hash slice at the current
    input's address to the linked SHA writer.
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

/-- The current input offset and the first outpoint write's return link. -/
def txidFrame (m : Memory) (sp base : Word) (j : Nat) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 16) (word (104 * j))) (sp - 8) (base + 681)

/-- The current index selects the 104-byte input record and the SHA writer
receives the address of its first 32 bytes, with the receiver in RDI. -/
theorem txidCall {j : Nat} {vec : Word} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (vecPtr : r 0 = vec) (index : r 14 = word j)
    (slot : UserSpan p.writable (sp + 16) 8) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 98272).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 640, r, f, m, fs⟩ (fun t =>
      t.pc = base + 98272 ∧ t.fsBase = fs ∧ t.mem = txidFrame m sp base j ∧
      t.regs 4 = sp - 8 ∧ t.regs 15 = r 15 ∧ t.regs 14 = word j ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13 ∧ t.regs 7 = r 13 ∧ t.regs 5 = vec + word (104 * j) ∧
      t.regs 6 = vec + word (104 * j) ∧ t.regs 2 = 32) := by
  x86_block code
  simp only [top, vecPtr, index, zeroAdd, addZero, inputOffset]
  refine ⟨slot, ?_⟩
  have stored := Eval.mapStore (v := word (104 * j)) code ex slot
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, index, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
