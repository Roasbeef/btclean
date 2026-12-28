import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.RV64.Chain.Model.NetworkBytes

/-!
  # The bytes of a BlockChain on x86-64

  This module writes down the part of a BlockChain that the header functions read
  and that no function changes. The binary for x86-64 has the methods of the clock
  at another address than the one for RV64.

  Checked claims:
  * `holds_blockChain`: the bytes have the fields that the header functions read.
  * `ChainFields.more`: the fields stay in a run with more inputs.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Chain.Model (Holds le le_length)
open BtcLean.Impl.ISA.RV64.Go (Extends Given)
open BtcLean.Consensus

/-- A BlockChain with the parameters at `c`, the clock at `t`, the index at `i` and
the view at `v`. The two words for the last checkpoint follow these bytes. -/
def blockChain (c t i v : Nat) (p : PowParams) : List (BitVec 8) :=
  le 8 0 ++ (le 8 0 ++ (le 32 0 ++ (le 8 c ++ (le 8 0xb0ec60 ++ (le 8 t ++ (le 32 0 ++
    (le 8 (p.targetTimespan / 4) ++ (le 8 (p.targetTimespan * 4) ++ (le 4 p.interval ++
      (le 36 0 ++ (le 8 i ++ (le 8 0 ++ (le 8 v ++ le 56 0)))))))))))))

/-- Its size. -/
theorem blockChain_length (c t i v : Nat) (p : PowParams) :
    (blockChain c t i v p).length = 240 := by
  simp [blockChain]

/-- What the bytes of a BlockChain at `b` say. -/
structure ChainFields (S : Given) (b : Word) (c t i v : Nat) (p : PowParams) : Prop where
  /-- The parameters. -/
  params : readLE S.start (b + 48#64) 8 = BitVec.ofNat 64 c
  /-- The table of the clock. -/
  table : readLE S.start (b + 56#64) 8 = 0xb0ec60#64
  /-- The clock. -/
  clock : readLE S.start (b + 64#64) 8 = BitVec.ofNat 64 t
  /-- The least duration of a period. -/
  least : readLE S.start (b + 104#64) 8 = BitVec.ofNat 64 (p.targetTimespan / 4)
  /-- The largest one. -/
  most : readLE S.start (b + 112#64) 8 = BitVec.ofNat 64 (p.targetTimespan * 4)
  /-- The number of blocks in a period. -/
  interval : readLE S.start (b + 120#64) 4 = BitVec.ofNat 64 p.interval
  /-- The index. -/
  index : readLE S.start (b + 160#64) 8 = BitVec.ofNat 64 i
  /-- The view. -/
  view : readLE S.start (b + 176#64) 8 = BitVec.ofNat 64 v
  /-- There are no checkpoints. -/
  none : readLE S.start (b + 8#64) 8 = 0#64
  /-- No function changes these fields. -/
  own : Within S.I (b, 240)

variable {S : Given} {a b c t i v : Nat} {p : PowParams}

/-- The bytes give these fields. -/
theorem holds_blockChain (at_ : Holds S b (blockChain c t i v p))
    (small : p.targetTimespan * 4 < 2 ^ 32)
    (low : c < 2 ^ 63 ∧ t < 2 ^ 63 ∧ i < 2 ^ 63 ∧ v < 2 ^ 63) :
    ChainFields S (BitVec.ofNat 64 b) c t i v p := by
  have few : p.interval ≤ p.targetTimespan := Nat.div_le_self ..
  have own := at_.within (blockChain_length c t i v p).ge
  have h1 := at_.right
  have h2 := h1.right.right
  have h3 := h2.right
  have h4 := h3.right
  have h5 := h4.right.right
  have h6 := h5.right
  have h7 := h6.right
  have h8 := h7.right.right
  have h9 := h8.right.right
  simp only [le_length, Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, own⟩
  all_goals rw [← BitVec.ofNat_add]
  · exact h2.left.number (by decide) (by omega)
  · exact h3.left.number (by decide) (by decide)
  · exact h4.left.number (by decide) (by omega)
  · exact h5.left.number (by decide) (by omega)
  · exact h6.left.number (by decide) (by omega)
  · exact h7.left.number (by decide) (by omega)
  · exact h8.left.number (by decide) (by omega)
  · exact h9.left.number (by decide) (by omega)
  · exact h1.left.number (by decide) (by decide)

/-- These fields stay in a run with more inputs. -/
theorem ChainFields.more {S' : Given} {b : Word} (e : Extends S S')
    (h : ChainFields S b c t i v p) : ChainFields S' b c t i v p where
  params := (e.read (h.own.part (by region))).trans h.params
  table := (e.read (h.own.part (by region))).trans h.table
  clock := (e.read (h.own.part (by region))).trans h.clock
  least := (e.read (h.own.part (by region))).trans h.least
  most := (e.read (h.own.part (by region))).trans h.most
  interval := (e.read (h.own.part (by region))).trans h.interval
  index := (e.read (h.own.part (by region))).trans h.index
  view := (e.read (h.own.part (by region))).trans h.view
  none := (e.read (h.own.part (by region))).trans h.none
  own := e.within h.own

end BtcLean.Impl.ISA.X86.Chain.Model
