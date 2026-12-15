import BtcLean.Impl.ISA.X86.EvalCheckerHashCall

/-!
  # Removing the signature's last byte on x86-64

  With a nonempty signature copy, the checker reads the hash type
  one byte before the endpoint and shortens the local vector in place.
  Version zero takes the branch past the witness amount comparison.

  Checked claims:
  * The checked load puts the last byte into R8.
  * The endpoint moves back by one before the checker reads its fields.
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

/-- The checker publishes the copy's endpoint and then shortens
the signature by one byte. -/
def shortened (m : Memory) (sp stop : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 24) stop) (sp + 24) (stop - 1)

/-- In base mode a nonempty signature copy supplies its last byte as
the hash type and leaves the shorter vector at the checker field loads. -/
theorem hashType {stop : Word}
    (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size)
    (bp : r 5 = sp + 208) (ver : r 13 = 0)
    (limit : r 12 = stop) (nonempty : r 7 ≠ stop)
    (read : UserSpan p.readable (stop - 1) 1)
    (away : DisjointRead (sp + 24) 8 (stop - 1) 1)
    (write : UserSpan p.writable (sp + 24) 8) :
    CheckedArrives p ⟨base + 299, r, f, m, fs⟩ (fun t =>
      t.pc = base + 349 ∧ t.fsBase = fs ∧ t.mem = shortened m sp stop ∧
      t.regs 8 = (m (stop - 1)).zeroExtend 64 ∧ t.regs 12 = stop - 1 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = sp + 208 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = 0 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  x86_block code
  simp only [bp, limit, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨write, ?_⟩
  have safe := Payload.textAway write ex
  have a := code.afterStore 8 stop safe
  x86_block a
  rw [limit, ite_eq_right (by simpa only [beq_iff_eq] using nonempty)]
  x86_block a
  have back : stop + 0xffffffffffffffff#64 = stop - 1 := by
    rw [BitVec.sub_eq_add_neg]
    rfl
  simp only [bp, limit, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, back]
  rw [away.read_store, Btcd.RiscV.readByte]
  refine ⟨read, write, ?_⟩
  have b := a.afterStore 8 (stop - 1) safe
  x86_block b
  rw [ver, ite_eq_left (by decide)]
  exact ⟨(ex.2 349 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    bp, rfl, ver, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
