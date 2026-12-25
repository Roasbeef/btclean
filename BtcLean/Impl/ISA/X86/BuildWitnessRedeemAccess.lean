import BtcLean.Impl.ISA.X86.BuildWitnessRedeem
import BtcLean.Impl.ISA.X86.FinalDataReturn
import BtcLean.Impl.ISA.X86.PushOnly

/-!
  # The stack area of btcd's search in a P2SH input on x86-64

  buildWitnessProgram calls IsPushOnlyScript, finalOpcodeData and IsWitnessProgram.
  All of them write to one area of 457 bytes.

  Checked claim:
  * IsPushOnlyScript and finalOpcodeData can run on the input script.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (LiveTables word)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {sp ptr cap g : Word} {sig : List UInt8}

/-- The lowest byte that the helper and its calls write. -/
def lowest (sp : Word) : Word := sp - 392

/-- The places of the three stack frames. -/
theorem lowest_at (sp : Word) : lowest sp + 392 = sp ∧ lowest sp + 296 = frame sp ∧
    Scan.bottom (Scan.frame (frame sp)) = lowest sp + 64 := by
  refine ⟨BitVec.sub_add_cancel _ _, ?_, ?_⟩ <;>
    simp [lowest, frame, Scan.bottom, Scan.frame, Next.frame, BitVec.sub_eq_add_neg,
      BitVec.add_assoc]

/-- Writes to a part of an area are writes to the area. -/
theorem framed_part {b off : Word} {n k : Nat} (h : Framed m out (b + off) k)
    (fits : off.toNat + k ≤ n) : Framed m out b n := fun x j away => by
  have := DisjointRead.storeField away off.toNat k fits
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  exact h x j this

/-- What the search in a P2SH input needs. The helper and its calls write to 457
bytes, and all inputs lie outside. -/
structure RedeemAccess (p : Permissions) (m : Memory) (sp g ptr cap : Word) (sig : List UInt8) :
    Prop where
  /-- IsPushOnlyScript is executable. -/
  scan : UserSpan p.executable btcdAMD64PushOnlyBase btcdAMD64PushOnly.size
  /-- So is finalOpcodeData. -/
  take : UserSpan p.executable btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size
  /-- So is the tokenizer. -/
  next : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size
  /-- IsPushOnlyScript is loaded. -/
  scanned : Mapped btcdAMD64PushOnlyBase btcdAMD64PushOnly m
  /-- So is finalOpcodeData. -/
  taken : Mapped btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData m
  /-- So is the tokenizer. -/
  parsed : Mapped btcdAMD64NextBase btcdAMD64Next m
  /-- The stack can be read. -/
  read : UserSpan p.readable (lowest sp) 457
  /-- The stack can be written. -/
  write : UserSpan p.writable (lowest sp) 457
  /-- The input script and the opcode tables lie outside the stack area. -/
  tables : Tokenizer.OutsideTables (lowest sp) 457 ptr sig.length btcdAMD64Slot
    btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The stack bound of the goroutine can be read. -/
  guard : UserSpan p.readable (g + 16) 8
  /-- It lies outside the area. -/
  safe : DisjointRead (lowest sp) 457 (g + 16) 8
  /-- The goroutine has enough stack. -/
  room : (readLE m (g + 16) 8).toNat < (lowest sp + 40).toNat
  /-- The flag of the write barrier can be read. -/
  barrier : UserSpan p.readable btcdAMD64Barrier 4
  /-- It lies outside the area. -/
  flag : DisjointRead (lowest sp) 457 btcdAMD64Barrier 4
  /-- The write barrier is off. -/
  disabled : readLE m btcdAMD64Barrier 4 = 0
  /-- The tokenizer can look up each opcode. -/
  lookup : ∀ i (hi : i < sig.length), Next.LookupAccess p ptr sig.length sig[i]
  /-- The opcode records can be read. -/
  opcode : ∀ op, UserSpan p.readable (Tokenizer.record btcdAMD64OpcodesBase op) 1
  /-- The opcode tables are in memory. -/
  live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The input script is in memory. -/
  contents : ∀ i (hi : i < sig.length), m (ptr + word i) = sig[i].toBitVec
  /-- It can be read. -/
  script : UserSpan p.readable ptr sig.length
  /-- The input script is short. -/
  short : sig.length < 2 ^ 31
  /-- It fits its capacity. -/
  fits : sig.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63

namespace RedeemAccess

/-- The premises survive writes to the stack area. -/
theorem after (h : RedeemAccess p m sp g ptr cap sig) (framed : Framed m out (lowest sp) 457) :
    RedeemAccess p out sp g ptr cap sig :=
  { h with
    scanned := framed.mapped (FinalData.textAway h.write h.scan) h.scanned
    taken := framed.mapped (FinalData.textAway h.write h.take) h.taken
    parsed := framed.mapped (FinalData.textAway h.write h.next) h.parsed
    room := by
      rw [framed _ _ h.safe]
      exact h.room
    disabled := (framed _ _ h.flag).trans h.disabled
    live := framed.tables h.tables h.live
    contents := fun i hi => (framed.byte h.tables.1 hi).trans (h.contents i hi) }

/-- The stack bound lies below the frames of both functions. -/
theorem deep (h : RedeemAccess p m sp g ptr cap sig) {off : Word}
    (place : 40 ≤ off.toNat ∧ off.toNat < 457) :
    (readLE m (g + 16) 8).toNat < (lowest sp + off).toNat := by
  have low := h.room
  have high := h.write.1
  rw [BitVec.toNat_add] at low ⊢
  change _ < ((lowest sp).toNat + 40) % 2 ^ 64 at low
  omega

/-- finalOpcodeData can run on the input script. -/
theorem final (h : RedeemAccess p m sp g ptr cap sig) :
    FinalData.Access p (lowest sp) g ptr sig where
  code := h.take
  next := h.next
  read := by simpa using h.read.field 0 320 (by decide)
  write := by simpa using h.write.field 0 320 (by decide)
  tables := by simpa using h.tables.field 0 320 (by decide)
  guard := h.guard
  safe := by simpa using h.safe.storeField 0 320 (by decide)
  barrier := h.barrier
  flag := by simpa using h.flag.storeField 0 320 (by decide)
  lookup := h.lookup

/-- IsPushOnlyScript can run on the input script. -/
theorem push (h : RedeemAccess p m sp g ptr cap sig) :
    PushOnly.Access p (Scan.frame (frame sp)) g ptr sig := by
  have place := (lowest_at sp).2.2
  have sub {a : Word} {n : Nat} (sep : DisjointRead (lowest sp) 457 a n) :
      Scan.Clear (Scan.frame (frame sp)) a n := by
    rw [Scan.Clear, place]
    exact sep.storeField 64 248 (by decide)
  refine ⟨⟨h.next, ?_, ?_, sub (FinalData.textAway h.write h.next), ?_, h.guard, sub h.safe,
    h.barrier, sub h.flag, h.lookup, h.opcode⟩, h.scan, sub (FinalData.textAway h.write h.scan)⟩
  · rw [place]
    exact h.read.field 64 248 (by decide)
  · rw [place]
    exact h.write.field 64 248 (by decide)
  · rw [place]
    exact h.tables.field 64 248 (by decide)

end RedeemAccess

end BtcLean.Impl.ISA.X86.BuildWitness
