import BtcLean.Impl.ISA.FinalDataImages
import BtcLean.Impl.ISA.RV64.NextSuccessAccess
import BtcLean.Impl.ISA.RV64.ScanNextAccess

/-!
  # The stack area of btcd's finalOpcodeData on RV64

  finalOpcodeData and the tokenizer that it calls write to 376 bytes of the stack.
  All offsets start at the lowest of these bytes. The stack pointer of the function is
  at offset 104, and the stack pointer of its caller is at offset 352. The function
  also stores the script pointer above the stack pointer of the caller.

  Checked claims:
  * With these permissions, Next can run at every position of the script.
  * Next keeps the saved words of the function, and all memory outside the area.
-/

namespace BtcLean.Impl.ISA.RV64.FinalData

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

/-- The function may use its stack area, and it may read its inputs. The inputs lie
outside the area. -/
structure Access (p : Permissions) (b g data : Word) (bytes : List UInt8) : Prop where
  /-- The function is executable. -/
  code : TextAccess p btcdRV64FinalOpcodeDataBase btcdRV64FinalOpcodeData.size
  /-- So is the tokenizer. -/
  next : TextAccess p btcdRV64NextBase btcdRV64Next.size
  /-- The area can be read. -/
  read : Span p.readable b 376
  /-- The area can be written. -/
  write : Span p.writable b 376
  /-- The area is aligned. -/
  aligned : b.toNat % 8 = 0
  /-- The script and the opcode tables lie outside the area. -/
  tables : OutsideTables b 376 data bytes.length btcdRV64Slot btcdRV64OpcodesBase
    btcdRV64SuccessBase
  /-- The stack bound of the goroutine can be read. -/
  guard : DataAccess p.readable (g + 16) 8
  /-- It lies outside the area. -/
  safe : DisjointRead b 376 (g + 16) 8
  /-- The flag of the write barrier can be read. -/
  barrier : DataAccess p.readable btcdRV64Barrier 4
  /-- It lies outside the area. -/
  flag : DisjointRead b 376 btcdRV64Barrier 4
  /-- The tokenizer can look up each opcode. -/
  lookup : ∀ i (hi : i < bytes.length), Next.LookupAccess p data bytes.length bytes[i]

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {b g data a : Word} {n : Nat}
  {bytes : List UInt8} {pos cap : Nat}

/-- Code is not writable. So it lies outside the area. -/
theorem textAway {k : Nat} (write : Span p.writable b k) (text : Span p.executable a n) :
    DisjointRead b k a n := by
  intro i hi
  by_contra! inside
  have bad := write.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm b, BitVec.sub_add_cancel] at bad
  exact p.protectedCode _ (text.2 i hi) bad

/-- The words that Next writes outside the tokenizer. -/
theorem slots (b : Word) : Next.frame (b + 104) = b ∧ Next.frame (b + 104) + 112 = b + 112 := by
  unfold Next.frame
  refine ⟨?_, ?_⟩ <;> bv_omega

/-- The words that the function and Next write outside the tokenizer do not
overlap the inputs of Next. -/
theorem Access.slot (h : Access p b g data bytes) (off : Nat) (which : off ∈ [0, 112, 128, 136,
    320]) :
    StackSlot (b + word off) (b + 232) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase btcdRV64Barrier bytes.length := by
  have fits : off + 8 ≤ 376 := by
    revert off
    decide
  have apart : ∀ off ∈ [0, 112, 128, 136, 320], ∀ i : Fin 88,
      8 ≤ (232 + BitVec.ofNat 64 i.val - word off).toNat := by decide
  exact ⟨DisjointRead.atOffsets _ (apart off which), h.tables.field off 8 fits,
    DisjointRead.storeField h.flag off 8 fits⟩

/-- A stopped call of Next needs these permissions. -/
theorem Access.entry (h : Access p b g data bytes) (top : r 2 = b + 104) (tok : r 10 = b + 232)
    (thread : r 27 = g) : Next.EntryAccess p r := by
  obtain ⟨base, -⟩ := slots b
  refine ⟨h.next, by rw [thread]; exact h.guard, ?_, ?_, ?_, ?_⟩
  · rw [top, base]
    simpa using Spend.rvSlot (off := 0) (n := 8) h.write h.aligned (by decide) (by decide)
      (by decide)
  · rw [top, base]
    simpa using Spend.rvSlot (off := 0) (n := 8) h.read h.aligned (by decide) (by decide)
      (by decide)
  · rw [tok]
    exact h.read.field 232 88 (by decide)
  · rw [tok]
    exact (Spend.rvSlot (n := 8) h.read h.aligned (by decide) (by decide) (by decide)).1

/-- Next can read a token at every position of the script. -/
theorem Access.push (h : Access p b g data bytes) (top : r 2 = b + 104) (tok : r 10 = b + 232)
    (thread : r 27 = g) (next : Mapped btcdRV64NextBase btcdRV64Next m)
    (room : (readLE m (g + 16) 8).toNat < (b + 104).toNat) (link : r 1 &&& ~~~1 = r 1)
    (input : Input m (b + 232) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap) (lt : pos < bytes.length)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63) :
    Next.PushAccess p r m data bytes pos cap lt := by
  obtain ⟨base, spill⟩ := slots b
  have text := textAway h.write h.next.2
  have zero : b + word 0 = b := BitVec.add_zero b
  refine ⟨bound, fits, limit, h.entry top tok thread, h.lookup pos lt, ?_, ?_, h.barrier, next,
    by rwa [thread, top], link, by rwa [tok], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tok]
    exact h.write.field 232 88 (by decide)
  · rw [top, spill]
    exact Spend.rvSlot h.write h.aligned (by decide) (by decide) (by decide)
  · rw [top, tok, base, ← zero]
    rw [zero]
    simpa only [zero] using h.slot 0 (by decide)
  · rw [top, tok, spill]
    exact h.slot 112 (by decide)
  · rw [tok]
    exact h.tables.field 232 88 (by decide)
  · rw [tok]
    exact h.flag.storeField 232 88 (by decide)
  · rw [top, base]
    exact fun i hi => le_trans (by decide : 8 ≤ 376) (text i hi)
  · rw [tok]
    exact text.storeField 232 88 (by decide)

/-- A read outside the three places that Next writes. -/
def Kept (b : Word) (m out : Memory) : Prop :=
  ∀ a n, DisjointRead b 8 a n → DisjointRead (b + 112) 8 a n → DisjointRead (b + 232) 88 a n →
    readLE out a n = readLE m a n

/-- A call of Next keeps all other memory. -/
theorem kept (top : r 2 = b + 104) (tok : r 10 = b + 232) (h : Next.Preserves r m out) :
    Kept b m out := by
  obtain ⟨base, spill⟩ := slots b
  unfold Next.Preserves at h
  rw [top, tok, spill, base] at h
  exact fun a n low arg recv => h a n recv low arg

/-- These places lie in the area. -/
theorem Kept.framed (h : Kept b m out) : Framed m out b 376 := fun a n off =>
  h a n (fun i hi => le_trans (by decide : 8 ≤ 376) (off i hi)) (off.storeField 112 8 (by decide))
    (off.storeField 232 88 (by decide))

/-- A word of the function itself survives a call of Next. -/
theorem Kept.word (h : Kept b m out) (off : Word)
    (place : off = 104 ∨ off = 128 ∨ off = 136 ∨ off = 320 ∨ off = 352) :
    readLE out (b + off) 8 = readLE m (b + off) 8 := by
  have low : DisjointRead (b + 0#64) 8 (b + off) 8 := DisjointRead.atOffsets _
    (by rcases place with rfl | rfl | rfl | rfl | rfl <;> decide)
  rw [BitVec.add_zero] at low
  exact h _ _ low (DisjointRead.atOffsets _
    (by rcases place with rfl | rfl | rfl | rfl | rfl <;> decide)) (DisjointRead.atOffsets _
    (by rcases place with rfl | rfl | rfl | rfl | rfl <;> decide))

end BtcLean.Impl.ISA.RV64.FinalData
