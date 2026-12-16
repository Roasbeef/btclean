import BtcLean.Impl.ISA.X86.EvalLegacyInputs

/-!
  # The x86-64 ordinary input count

  A zero ANYONECANPAY flag reloads the first two vector endpoints.
  The linked signed shift and reciprocal multiplication recover
  the number of 104-byte transaction inputs.

  Checked claims:
  * The actual ordinary branch supplies the entire input count to the writer.
  * The saved count and the active input fields use the same register value.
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

/-- The local input count and pushed CompactSize return link. -/
def allCountFrame (m : Memory) (sp base : Word) (n : Nat) : Memory :=
  storeLE 8 (storeLE 4 m (sp + 28) (word n)) (sp - 8) (base + 2130)

/-- The clear ANYONECANPAY flag leads to the input vector and
its exact count, then to the linked CompactSize writer. -/
theorem allCount {tx : Word} {n : Nat} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (arg : r 15 = tx) (top : r 4 = sp) (mask : r 5 = 0)
    (header : UserSpan p.readable tx 16) (write : UserSpan p.writable (sp + 28) 4)
    (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + -6447504).toNat < 2 ^ 47)
    (gap : (readLE m (tx + 8) 8).toNat = (readLE m tx 8).toNat + 104 * n)
    (small : n ≤ 2 ^ 15) :
    CheckedArrives p ⟨base + 262, r, f, m, fs⟩ (fun t =>
      t.pc = base + -6447504 ∧ t.fsBase = fs ∧ t.mem = allCountFrame m sp base n ∧
      t.regs 4 = sp - 8 ∧ t.regs 15 = tx ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13 ∧ t.regs 7 = r 13 ∧ t.regs 5 = word n ∧ t.regs 6 = word n) := by
  x86_block code
  simp only [mask, ite_eq_left (show (BitVec.zeroExtend 64
    (BitVec.truncate 32 (0 : Word)) == 0) = true by decide)]
  x86_block code
  simp only [arg, top, addZero, zeroAdd, inputCount gap small]
  refine ⟨Spend.xSlot header (by decide), ?_, write, ?_⟩
  · simpa using header.field 0 8 (by decide)
  have stored := Eval.mapStore (v := word n) code ex write
  x86_block stored
  simp only [top, BitVec.reduceAdd]
  refine ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, arg, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change ((word n).truncate 32).zeroExtend 64 = word n
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.truncate,
    BitVec.zeroExtend]
  omega

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
