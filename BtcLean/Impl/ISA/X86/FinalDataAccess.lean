import BtcLean.Impl.ISA.X86.FinalDataEntry
import BtcLean.Impl.ISA.X86.NextSuccessAccess

/-!
  # The stack area of btcd's finalOpcodeData on x86-64

  finalOpcodeData and the tokenizer that it calls write to 320 bytes of the
  stack. The script, the opcode tables and the runtime words lie outside.

  Checked claims:
  * With these permissions, Next can run at every position of the script.
  * Next keeps the saved words of the function, and all memory outside the area.
-/

namespace BtcLean.Impl.ISA.X86.FinalData

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

/-- The function may use its stack area, and it may read its inputs. The inputs lie
outside the area. -/
structure Access (p : Permissions) (b g data : Word) (bytes : List UInt8) : Prop where
  /-- The function is executable. -/
  code : UserSpan p.executable btcdAMD64FinalOpcodeDataBase btcdAMD64FinalOpcodeData.size
  /-- So is the tokenizer. -/
  next : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size
  /-- The area can be read. -/
  read : UserSpan p.readable b 320
  /-- The area can be written. -/
  write : UserSpan p.writable b 320
  /-- The script and the opcode tables lie outside the area. -/
  tables : OutsideTables b 320 data bytes.length btcdAMD64Slot btcdAMD64OpcodesBase
    btcdAMD64SuccessBase
  /-- The stack bound of the goroutine can be read. -/
  guard : UserSpan p.readable (g + 16) 8
  /-- It lies outside the area. -/
  safe : DisjointRead b 320 (g + 16) 8
  /-- The flag of the write barrier can be read. -/
  barrier : UserSpan p.readable btcdAMD64Barrier 4
  /-- It lies outside the area. -/
  flag : DisjointRead b 320 btcdAMD64Barrier 4
  /-- The tokenizer can look up each opcode. -/
  lookup : ∀ i (hi : i < bytes.length), Next.LookupAccess p data bytes.length bytes[i]

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {b g data a : Word} {n : Nat}
  {bytes : List UInt8} {pos cap : Nat}

/-- Code is not writable. So it lies outside the area. -/
theorem textAway {k : Nat} (write : UserSpan p.writable b k) (text : UserSpan p.executable a n) :
    DisjointRead b k a n := by
  intro i hi
  by_contra! inside
  have bad := (write.2 _ inside).2
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm b, BitVec.sub_add_cancel] at bad
  exact p.protectedCode _ (text.2 i hi).2 bad

/-- The words below the return address of Next. -/
theorem slots (b : Word) : b + 40 - 8 = b + word 32 ∧ Next.frame (b + 40) + 72 = b + word 0 ∧
    Next.frame (b + 40) + 120 = b + word 48 := by
  unfold Next.frame word
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

/-- The words that the function and Next write outside the tokenizer do not
overlap the inputs of Next. -/
theorem Access.slot (h : Access p b g data bytes) (off : Nat) (which : off ∈ [0, 32, 40, 48, 64,
    72, 256]) :
    StackSlot (b + word off) (b + 168) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length := by
  have fits : off + 8 ≤ 320 := by
    revert off
    decide
  have apart : ∀ off ∈ [0, 32, 40, 48, 64, 72, 256], ∀ i : Fin 88,
      8 ≤ (168 + BitVec.ofNat 64 i.val - word off).toNat := by decide
  exact ⟨DisjointRead.atOffsets _ (apart off which), h.tables.field off 8 fits,
    DisjointRead.storeField h.flag off 8 fits⟩

/-- A stopped call of Next needs these permissions. -/
theorem Access.entry (h : Access p b g data bytes) (top : r 4 = b + 40) (tok : r 0 = b + 168)
    (thread : r 14 = g) : Next.EntryAccess p r := by
  obtain ⟨base, -, -⟩ := slots b
  refine ⟨h.next, by rw [thread]; exact h.guard, ?_, ?_, ?_, ?_⟩
  · rw [top, base]
    exact h.write.field 32 8 (by decide)
  · rw [top, base]
    exact h.read.field 32 8 (by decide)
  · rw [top]
    exact h.read.field 40 8 (by decide)
  · rw [tok]
    exact h.read.field 168 88 (by decide)

/-- Next can read a token at every position of the script. -/
theorem Access.push (h : Access p b g data bytes) (top : r 4 = b + 40) (tok : r 0 = b + 168)
    (thread : r 14 = g) (low : r 46 = 0) (high : r 47 = 0)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (room : (readLE m (g + 16) 8).toNat < (b + 40).toNat)
    (link : (readLE m (b + 40) 8).toNat < 2 ^ 47)
    (input : Input m (b + 168) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap) (lt : pos < bytes.length)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63) :
    Next.PushAccess p r m data bytes pos cap lt := by
  obtain ⟨base, record, spill⟩ := slots b
  have text := textAway h.write h.next
  refine ⟨bound, fits, limit, h.entry top tok thread, h.lookup pos lt, ?_, ?_, ?_, h.barrier,
    next, by rwa [thread, top], by rwa [top], ?_, by rwa [tok],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, low, high⟩
  · rw [tok]
    exact h.write.field 168 88 (by decide)
  · rw [top, spill]
    exact h.write.field 48 8 (by decide)
  · rw [top, record]
    exact ⟨h.write.field 0 8 (by decide), h.read.field 0 8 (by decide)⟩
  · rw [tok, top]
    exact DisjointRead.atOffsets _ (by decide)
  · rw [top, tok, base]
    exact h.slot 32 (by decide)
  · rw [top, tok, spill]
    exact h.slot 48 (by decide)
  · rw [top, tok, record]
    exact h.slot 0 (by decide)
  · rw [tok]
    exact h.tables.field 168 88 (by decide)
  · rw [tok]
    exact h.flag.storeField 168 88 (by decide)
  · rw [top, base]
    exact DisjointRead.storeField text 32 8 (by decide)
  · rw [tok]
    exact text.storeField 168 88 (by decide)
  · rw [top, spill]
    exact DisjointRead.storeField text 48 8 (by decide)
  · rw [top, record]
    exact DisjointRead.storeField text 0 8 (by decide)

/-- A read outside the four places that Next writes. -/
def Kept (b : Word) (m out : Memory) : Prop :=
  ∀ a n, DisjointRead b 40 a n → DisjointRead (b + 48) 8 a n → DisjointRead (b + 168) 88 a n →
    readLE out a n = readLE m a n

/-- A call of Next keeps all other memory. -/
theorem kept (top : r 4 = b + 40) (tok : r 0 = b + 168) (h : Next.Preserves r m out) :
    Kept b m out := by
  obtain ⟨base, record, spill⟩ := slots b
  unfold Next.Preserves at h
  rw [top, tok, base, record, spill] at h
  exact fun a n low arg recv => h a n recv (DisjointRead.storeField low 32 8 (by decide)) arg
    (DisjointRead.storeField low 0 8 (by decide))

/-- These places lie in the area. -/
theorem Kept.framed (h : Kept b m out) : Framed m out b 320 := fun a n off => by
  refine h a n ?_ (off.storeField 48 8 (by decide)) (off.storeField 168 88 (by decide))
  have := DisjointRead.storeField off 0 40 (by decide)
  rwa [show b + BitVec.ofNat 64 0 = b from BitVec.add_zero b] at this

/-- A word of the function itself survives a call of Next. -/
theorem Kept.word (h : Kept b m out) (off : Word)
    (place : off = 40 ∨ off = 64 ∨ off = 72 ∨ off = 256 ∨ off = 288 ∨ off = 296) :
    readLE out (b + off) 8 = readLE m (b + off) 8 := by
  have low : DisjointRead (b + 0#64) 40 (b + off) 8 := DisjointRead.atOffsets _
    (by rcases place with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  rw [BitVec.add_zero] at low
  exact h _ _ low (DisjointRead.atOffsets _
    (by rcases place with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (DisjointRead.atOffsets _
    (by rcases place with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))

end BtcLean.Impl.ISA.X86.FinalData
