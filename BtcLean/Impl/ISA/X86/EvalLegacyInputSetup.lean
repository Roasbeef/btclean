import BtcLean.Impl.ISA.X86.EvalLegacyAllCount

/-!
  # The x86-64 ordinary legacy input loop

  Both the chosen index and the current index use the 104-byte
  CTxIn stride. The helper's count determines the nonempty branch.

  Checked claims:
  * The selected input and the first cursor are distinct values.
  * The caller stores the selected record offset and a local pointer
    before starting the loop at zero.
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

/-- Two scaled additions followed by the final shift compute the
byte offset of a 104-byte input. -/
theorem inputOffset (i : Nat) :
    ((word i + ((word i + (word i <<< 1)) <<< 2)) <<< 3) = word (104 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

/-- The caller's selected input offset and its four-byte temporary pointer. -/
def loopFrame (m : Memory) (sp : Word) (i : Nat) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 72) (word (104 * i))) (sp + 32) (sp + 152)

/-- A valid selected slot forces the nonempty input arm. It records the
selected offset and starts the actual input index at zero. -/
theorem loopStart {i n : Nat} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (selected : r 14 = word i) (count : r 5 = word n)
    (valid : i < n) (small : n ≤ 2 ^ 15) (write : UserSpan p.writable sp 792) :
    CheckedArrives p ⟨base + 2130, r, f, m, fs⟩ (fun t =>
      t.pc = base + 324 ∧ t.fsBase = fs ∧ t.mem = loopFrame m sp i ∧
      t.regs 4 = sp ∧ t.regs 15 = r 15 ∧ t.regs 14 = 0 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13) := by
  have nonzero : ((word n).truncate 32).zeroExtend 64 ≠ 0 := by
    intro eq
    have bad := congrArg BitVec.toNat eq
    simp only [word, BitVec.toNat_ofNat, BitVec.truncate, BitVec.zeroExtend,
      BitVec.toNat_setWidth] at bad
    change n % 2 ^ 64 % 2 ^ 32 % 2 ^ 64 = 0 at bad
    omega
  x86_block code
  simp only [count, Bool.not_eq_true', beq_eq_false_iff_ne]
  erw [ite_eq_left nonzero]
  x86_block code
  simp only [top, selected, zeroAdd, addZero, inputOffset]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have set := Eval.mapStore (v := word (104 * i)) code ex
    (show UserSpan p.writable (sp + 72) 8 from Spend.xSlot write (by decide))
  x86_block set
  simp only [top, zeroAdd]
  exact ⟨Spend.xSlot write (by decide), (ex.2 324 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, top, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
