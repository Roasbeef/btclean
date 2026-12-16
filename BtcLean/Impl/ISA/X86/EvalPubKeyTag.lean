import BtcLean.Impl.ISA.X86.EvalPubKeySave

/-!
  # The public key verifier measures the copied key on x86-64

  The verifier only receives the key pointer. Its own three byte
  tests select the size passed to the linked SEC1 parser.

  Checked claims:
  * All recognized SEC1 tags select exactly their original key length.
  * Both lengths rejoin immediately before the parser's argument setup.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data obj pub vec digest : Word} {s t u : State} {n : Nat}

private def pair (tag : UInt8) (offset : Word) :=
  let low := ((tag.toBitVec.zeroExtend 64 + offset).truncate 32).zeroExtend 64 <<< 56
  let one := ((1 : BitVec 8).zeroExtend 64) <<< 56
  decide (low.toNat < one.toNat) || low == one

private theorem forms (tag : UInt8) (valid : 0 < Spend.keySize tag) :
    pair tag (-2) = true ∧ Spend.keySize tag = 33 ∨
    pair tag (-2) ≠ true ∧ Spend.keySize tag = 65 ∧ (pair tag (-6) = true ∨ tag = 4) := by
  have all : ∀ i : Fin 256, let b : UInt8 := ⟨⟨i⟩⟩
      0 < Spend.keySize b →
      pair b (-2) = true ∧ Spend.keySize b = 33 ∨
      pair b (-2) ≠ true ∧ Spend.keySize b = 65 ∧ (pair b (-6) = true ∨ b = 4) := by
    decide +kernel
  exact all tag.toBitVec.toFin valid

/-- A recognized stored tag sets RCX to the SEC1 length selected by
the independent shape test and keeps the three argument pointers. -/
theorem measure (code : Mapped base coreAMD64PubKeyVerify m)
    (ex : UserSpan p.executable base coreAMD64PubKeyVerify.size)
    (tag : UInt8) (val : m (r 7) = tag.toBitVec) (read : UserSpan p.readable (r 7) 1)
    (valid : 0 < Spend.keySize tag) :
    CheckedArrives p ⟨base + 38, r, f, m, fs⟩ (fun t =>
      t.pc = base + 117 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 1 = word (Spend.keySize tag) ∧
      t.regs 4 = r 4 ∧ t.regs 3 = r 3 ∧ t.regs 5 = r 5 ∧ t.regs 7 = r 7 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  x86_block code
  simp only [addZero, zeroAdd, Btcd.RiscV.readByte, val]
  refine ⟨read, ?_⟩
  rcases forms tag valid with ⟨small, length⟩ | ⟨big, length, tags⟩
  · erw [ite_eq_left small, length]
    x86_block code
    exact ⟨(ex.2 117 (by decide +kernel)).1, _, .refl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  erw [ite_eq_right big, length]
  x86_block code
  simp only [zeroAdd]
  by_cases hybrid : pair tag (-6) = true
  · erw [ite_eq_left hybrid]
    x86_block code 117
    exact ⟨(ex.2 117 (by decide +kernel)).1, _, .refl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  erw [ite_eq_right hybrid]
  have plain := tags.resolve_left hybrid
  subst tag
  x86_block code
  x86_block code 117
  exact ⟨(ex.2 117 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
