import BtcLean.Impl.ISA.RV64.EvalReader
import BtcLean.Impl.ISA.RV64.GetOpVector

/-!
  # An unallocated data vector in the RV64 interpreter

  EvalScript places the output vector at SP+312 and passes its address
  to the token reader. The reader borrows the next 112 bytes below SP.
  All pointers in the initially unallocated header are zero.

  Checked claims:
  * The vector and both output references avoid the reader frame.
  * An unallocated vector satisfies the reader's space conditions.
  * The call establishes the checked reader input and output permissions.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp data guard : Word} {r rs : Nat → Word} {m : Memory} {p : Permissions}
  {bytes : List UInt8}

/-- A writable range is disjoint from every executable byte. -/
theorem writableApart {a b : Word} {n k : Nat}
    (write : Span p.writable a n) (text : Span p.executable b k) : DisjointRead a n b k := by
  intro i hi
  by_contra! inside
  have bad := write.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a,
    BitVec.sub_add_cancel] at bad
  exact p.protectedCode _ (text.2 i hi) bad

/-- The three header words are separate from the other outputs.
The nonwrapping frame puts the vector at a nonzero address. -/
theorem vectorSpace (reader : Reader p m base sp guard data bytes.length)
    (write : Span p.writable sp 1744) (script : DisjointRead sp 1744 data bytes.length) :
    Core.Output.Space (slots sp) 112 (sp + 312) 0 0 (base + 0xa50a)
      coreRV64GetOp data bytes := by
  have nz : sp + 312 ≠ 0 := by
    intro zero
    have h := congrArg BitVec.toNat zero
    have bound := write.1
    rw [BitVec.toNat_add] at h
    change (sp.toNat + 312) % 2^64 = 0 at h
    omega
  have safe := writableApart write reader.exec.2
  have zero (a : Word) (n : Nat) : DisjointRead 0 0 a n := fun _ _ => Nat.zero_le _
  have empty (a : Word) (n : Nat) : DisjointRead a n 0 0 := fun _ h => (Nat.not_lt_zero _ h).elim
  refine ⟨by decide, nz, by decide, ?_, ⟨empty _ _, empty _ _, empty _ _⟩,
    zero _ _, safe.storeField 312 24 (by decide), script.storeField 312 24 (by decide),
    zero _ _, zero _ _⟩
  exact ⟨(belowReader sp).field 312 24 (by decide),
    DisjointRead.atOffsets sp (by decide), DisjointRead.atOffsets sp (by decide)⟩

/-- The reader has the input, frame and output permissions required by
the vector path. Its caller supplies the entire readable script suffix. -/
theorem vectorAccess (access : Span p.readable sp 1744)
    (write : Span p.writable sp 1744) (aligned : sp.toNat % 8 = 0)
    (reader : Reader p m base sp guard data bytes.length)
    (read : Span p.readable data bytes.length)
    (area : GetOp.area rs = slots sp) (it : rs 10 = sp + 208)
    (dst : rs 12 = sp + 204) (vec : rs 13 = sp + 312) :
    GetOp.ReaderAccess p (base + 0xa50a) rs m data bytes.length ∧
      Span p.readable (rs 13) 24 ∧ Span p.writable (rs 13) 24 ∧ (rs 13).toNat % 8 = 0 := by
  have cell : GetOp.guardAddress (base + 0xa50a) m = guard := by
    rw [GetOp.guardAddress, BitVec.add_assoc]
    exact reader.cell.2.1
  have header : DataAccess p.readable (sp + 312) 8 :=
    Spend.rvSlot access aligned (by decide) (by decide) (by decide)
  refine ⟨⟨reader.exec, ?_, ?_, ?_, ?_, ?_, read, ?_, ?_, ?_⟩, ?_⟩
  · rw [BitVec.add_assoc]
    exact reader.cell.1
  · rw [cell]
    exact reader.key.1
  · rw [area]
    exact reader.read
  · rw [area]
    exact reader.write
  · rw [area]
    change (sp + -112).toNat % 8 = 0
    rw [BitVec.toNat_add]
    change (sp.toNat + 18446744073709551504) % 2^64 % 8 = 0
    omega
  · rw [it]
    exact Spend.rvSlot access aligned (by decide) (by decide) (by decide)
  · rw [it]
    exact Spend.rvSlot write aligned (by decide) (by decide) (by decide)
  · rw [dst]
    exact Spend.rvSlot write aligned (by decide) (by decide) (by decide)
  · rw [vec]
    exact ⟨access.field 312 24 (by decide), write.field 312 24 (by decide), header.1⟩

end BtcLean.Impl.ISA.RV64.Eval
