import BtcLean.Impl.ISA.RV64.BuildWitnessRedeem
import BtcLean.Impl.ISA.RV64.FinalDataReturn
import BtcLean.Impl.ISA.RV64.PushOnly

/-!
# The memory for the search in a P2SH input on RV64

For a P2SH input, btcd's `buildWitnessProgram` calls `IsPushOnlyScript`,
`finalOpcodeData` and `IsWitnessProgram`. This module states what the calls need: the
code, the inputs and a stack area of 505 bytes.

Checked claims:

* `RedeemAccess.after`: the needs survive all writes to the stack area.
* `RedeemAccess.push` and `RedeemAccess.final`: they give the needs of the proofs of
  the first two functions.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (LiveTables word)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {sp g ptr cap : Word} {sig : List UInt8}

/-- The lowest byte that the function and its calls write. The stack pointer of the
function is `sp`. -/
def lowest (sp : Word) : Word := sp - 352

/-- The places of the stack frames. -/
theorem lowest_at (sp : Word) : lowest sp + 352 = sp ∧ sp + (-104) = lowest sp + 248 ∧
    Next.frame (sp + (-104)) = lowest sp + 144 := by
  refine ⟨BitVec.sub_add_cancel _ _, ?_, ?_⟩ <;>
    simp [lowest, Next.frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-- Writes to a part of an area are writes to the area. -/
theorem framed_part {b off : Word} {n k : Nat} (h : Framed m out (b + off) k)
    (fits : off.toNat + k ≤ n) : Framed m out b n := fun x j away => by
  have := DisjointRead.storeField away off.toNat k fits
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  exact h x j this

/-- What the search in a P2SH input needs. The function and its calls write to 505
bytes, and all inputs lie outside. -/
structure RedeemAccess (p : Permissions) (m : Memory) (sp g ptr cap : Word) (sig : List UInt8) :
    Prop where
  /-- `IsPushOnlyScript` is executable. -/
  scan : TextAccess p btcdRV64PushOnlyBase btcdRV64PushOnly.size
  /-- So is `finalOpcodeData`. -/
  take : TextAccess p btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size
  /-- So is the tokenizer. -/
  next : TextAccess p btcdRV64NextBase btcdRV64Next.size
  /-- `IsPushOnlyScript` is loaded. -/
  scanned : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly m
  /-- So is `finalOpcodeData`. -/
  taken : Mapped btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData m
  /-- So is the tokenizer. -/
  parsed : Mapped btcdRV64NextBase btcdRV64Next m
  /-- The stack area can be read. -/
  read : Span p.readable (lowest sp) 505
  /-- The stack area can be written. -/
  write : Span p.writable (lowest sp) 505
  /-- The stack area is aligned. -/
  aligned : (lowest sp).toNat % 8 = 0
  /-- The input script and the opcode tables lie outside the stack area. -/
  tables : Tokenizer.OutsideTables (lowest sp) 505 ptr sig.length btcdRV64Slot
    btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The stack bound of the goroutine can be read. -/
  guard : DataAccess p.readable (g + 16) 8
  /-- It lies outside the area. -/
  safe : DisjointRead (lowest sp) 505 (g + 16) 8
  /-- The goroutine has enough stack. -/
  room : (readLE m (g + 16) 8).toNat < (lowest sp + 104).toNat
  /-- The flag of the write barrier can be read. -/
  barrier : DataAccess p.readable btcdRV64Barrier 4
  /-- It lies outside the area. -/
  flag : DisjointRead (lowest sp) 505 btcdRV64Barrier 4
  /-- The write barrier is off. -/
  disabled : readLE m btcdRV64Barrier 4 = 0
  /-- The tokenizer can look up each opcode. -/
  lookup : ∀ i (hi : i < sig.length), Next.LookupAccess p ptr sig.length sig[i]
  /-- The opcode records can be read. -/
  opcode : ∀ op, DataAccess p.readable (Tokenizer.record btcdRV64OpcodesBase op) 1
  /-- The opcode tables are in memory. -/
  live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The input script is in memory. -/
  contents : ∀ i (hi : i < sig.length), m (ptr + word i) = sig[i].toBitVec
  /-- It can be read. -/
  script : Span p.readable ptr sig.length
  /-- The input script is short. -/
  short : sig.length < 2 ^ 31
  /-- It fits its capacity. -/
  fits : sig.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63

namespace RedeemAccess

/-- The premises survive writes to the stack area. -/
theorem after (h : RedeemAccess p m sp g ptr cap sig) (framed : Framed m out (lowest sp) 505) :
    RedeemAccess p out sp g ptr cap sig :=
  { h with
    scanned := framed.mapped (FinalData.textAway h.write h.scan.2) h.scanned
    taken := framed.mapped (FinalData.textAway h.write h.take.2) h.taken
    parsed := framed.mapped (FinalData.textAway h.write h.next.2) h.parsed
    room := by
      rw [framed _ _ h.safe]
      exact h.room
    disabled := (framed _ _ h.flag).trans h.disabled
    live := framed.tables h.tables h.live
    contents := fun i hi => (framed.byte h.tables.1 hi).trans (h.contents i hi) }

/-- The stack bound lies below the frames of both functions. -/
theorem deep (h : RedeemAccess p m sp g ptr cap sig) {off : Word}
    (place : 104 ≤ off.toNat ∧ off.toNat < 505) :
    (readLE m (g + 16) 8).toNat < (lowest sp + off).toNat := by
  have low := h.room
  have high := h.write.1
  rw [BitVec.toNat_add] at low ⊢
  change _ < ((lowest sp).toNat + 104) % 2 ^ 64 at low
  omega

/-- `finalOpcodeData` can run on the input script. -/
theorem final (h : RedeemAccess p m sp g ptr cap sig) :
    FinalData.Access p (lowest sp) g ptr sig where
  code := h.take
  next := h.next
  read := by simpa using h.read.field 0 376 (by decide)
  write := by simpa using h.write.field 0 376 (by decide)
  aligned := h.aligned
  tables := by simpa using h.tables.field 0 376 (by decide)
  guard := h.guard
  safe := by simpa using h.safe.storeField 0 376 (by decide)
  barrier := h.barrier
  flag := by simpa using h.flag.storeField 0 376 (by decide)
  lookup := h.lookup

/-- `IsPushOnlyScript` can run on the input script. -/
theorem push (h : RedeemAccess p m sp g ptr cap sig) :
    PushOnly.Access p (sp + (-104)) g ptr sig := by
  obtain ⟨-, own, place⟩ := lowest_at sp
  have sub {a : Word} {n : Nat} (sep : DisjointRead (lowest sp) 505 a n) :
      Scan.Clear (sp + (-104)) a n := by
    rw [Scan.Clear, place]
    exact sep.storeField 144 224 (by decide)
  refine ⟨⟨h.next, ?_, ?_, ?_, ?_, ?_, sub (FinalData.textAway h.write h.next.2), ?_, h.guard,
    sub h.safe, h.barrier, sub h.flag, h.lookup, h.opcode⟩, h.scan, ?_⟩
  · rw [own]
    exact h.read.field 248 120 (by decide)
  · rw [own]
    exact h.write.field 248 120 (by decide)
  · rw [own]
    exact (Spend.rvSlot (off := 248) (n := 8) h.read h.aligned (by decide) (by decide)
      (by decide)).1
  · rw [place]
    exact Spend.rvSlot h.write h.aligned (by decide) (by decide) (by decide)
  · rw [place]
    exact Spend.rvSlot h.read h.aligned (by decide) (by decide) (by decide)
  · rw [place]
    exact h.tables.field 144 224 (by decide)
  · rw [own]
    exact (FinalData.textAway h.write h.scan.2).storeField 248 120 (by decide)

end RedeemAccess

end BtcLean.Impl.ISA.RV64.BuildWitness
