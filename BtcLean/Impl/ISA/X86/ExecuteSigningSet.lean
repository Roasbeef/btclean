import BtcLean.Impl.ISA.X86.ExecuteSigningOmit

/-!
  # Reading back a signing script update

  Checked claims:
  * The two linked store paths produce the selected slice or nil.
  * All three words can be read back without changing any other field.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The live index comparison selects the stores at the actual destination. -/
theorem signingSet (selected : Bool)
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (lo : r 46 = 0) (hi : r 47 = 0) (write : UserSpan p.writable (r 1) 96)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (clear : DisjointRead (r 1) 96 btcdAMD64Barrier 4) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + (if selected then 338 else 402),
      r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 297 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 0 ∧ t.regs 2 = r 2 ∧ t.regs 6 = r 6 ∧
      t.regs 8 = r 8 ∧ t.regs 9 = r 9 ∧ t.regs 10 = r 10 ∧
      t.mem = signingWrite m (r 1) (if selected then r 8 else 0)
        (if selected then r 6 else 0) (if selected then r 9 else 0)) := by
  cases selected
  · exact signingOmit mapped ex lo hi write barrier disabled clear
  exact signingSelect mapped ex write barrier disabled clear

/-- The three stores modify only the 24-byte script slice. -/
theorem signingWrite_frame {dst cap : Word} :
    Framed m (signingWrite m dst ptr len cap) (dst + 40) 24 := by
  intro x k gap
  have a := gap.storeField 0 8 (by decide)
  have b := gap.storeField 8 8 (by decide)
  have c := gap.storeField 16 8 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at a b c
  erw [signingWrite, a.read_store, c.read_store, b.read_store]

/-- The pointer, length and capacity are all readable from the reached stores. -/
theorem signingWrite_fields {dst cap : Word} :
    let out := signingWrite m dst ptr len cap
    readLE out (dst + 40) 8 = ptr ∧ readLE out (dst + 48) 8 = len ∧
      readLE out (dst + 56) 8 = cap := by
  simp (disch := decide) only [signingWrite, DisjointRead.read_field, Scan.read_eight,
    and_self]

end BtcLean.Impl.ISA.X86.Execute
