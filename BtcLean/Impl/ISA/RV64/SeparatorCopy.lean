import BtcLean.Impl.ISA.RV64.SeparatorTest

/-!
  # Copying the kept tokens in RV64 removeOpcodeRaw

  The first separator allocates a buffer as large as the script and copies
  all bytes before it. After that, each other token is appended.

  Checked claims:
  * The allocation is asked for an empty byte slice with the script length
    as capacity.
  * The first move receives the buffer, the script and the previous boundary.
  * Later moves receive the first free buffer byte and the bytes of one
    token.
  * Each move returns to the loop head with the saved output header.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Execute (frameStore)
open BtcLean.Impl.ISA.RV64.Deletion (sliceOffset word_value)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp src buf : Word}
  {size cap pos next len : Nat}

/-- The first separator asks for a buffer as large as the script. -/
theorem reserveCall (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (read : Span p.readable sp 225) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (nil : readLE m (sp + 176) 8 = 0) (sizeSlot : readLE m (sp + 208) 8 = word size) :
    CheckedArrives p ⟨btcdRV64RemoveOpcodeRawBase + 196, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceTrampolineBase ∧
      t.regs 1 = btcdRV64RemoveOpcodeRawBase + 226 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = btcdRV64ByteTypeBase ∧ t.regs 11 = 0 ∧ t.regs 12 = word size ∧ t.mem = m) := by
  rv_block mapped
  rw [stack, nil, ite_eq_left (by decide)]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [stack, sizeSlot]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

/-- The output header after a copy: capacity, length and pointer. -/
def headerSaved (m : Memory) (sp buf : Word) (size len : Nat) : Memory :=
  let m := storeLE 8 m (sp + 64) (word size)
  let m := storeLE 8 m (sp + 56) (word len)
  storeLE 8 m (sp + 176) buf

/-- The same three words in the store order of a later copy. -/
def appendSaved (m : Memory) (sp buf : Word) (size len : Nat) : Memory :=
  let m := storeLE 8 m (sp + 56) (word len)
  let m := storeLE 8 m (sp + 176) buf
  storeLE 8 m (sp + 64) (word size)

/-- The first copy receives the buffer and the bytes before the separator. -/
theorem firstCall (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (safe : DisjointRead sp 225 btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (write : Span p.writable sp 225) (read : Span p.readable sp 225)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp) (bufAt : r 10 = buf)
    (last : signed32 (readLE m (sp + 52) 4) = (pos : Int))
    (srcSlot : readLE m (sp + 200) 8 = src) (sizeSlot : readLE m (sp + 208) 8 = word size)
    (capSlot : readLE m (sp + 216) 8 = word cap)
    (inside : pos ≤ size) (fits : size ≤ cap) (fit : cap < 2 ^ 63) (small : size < 2 ^ 31) :
    CheckedArrives p ⟨btcdRV64RemoveOpcodeRawBase + 226, r, m⟩ (fun t =>
      t.pc = btcdRV64MemmoveTrampolineBase ∧ t.regs 1 = btcdRV64RemoveOpcodeRawBase + 286 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = buf ∧ t.regs 11 = src ∧
      t.regs 12 = word pos ∧ t.mem = headerSaved m sp buf size pos) := by
  rv_block mapped
  rw [stack, cursor_word (by omega) last, capSlot]
  iterate 2 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by rw [word_value (by omega), word_value (by omega)]; simp; omega)]
  rv_block mapped
  rw [stack, sizeSlot]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by rw [word_value (by omega), word_value (by omega)]; simp; omega)]
  rv_block mapped 272
  iterate 3
    rv_block mapped
    simp only [stack, store64, bufAt]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  rv_block mapped
  rw [stack]
  repeat rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  rw [srcSlot]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, rfl, stack, rfl, bufAt, rfl, rfl, rfl⟩

/-- An append receives the first free buffer byte and the bytes of one token. -/
theorem appendCall (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (safe : DisjointRead sp 225 btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (write : Span p.writable sp 225) (read : Span p.readable sp 225)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (bufSlot : readLE m (sp + 176) 8 = buf) (some : buf ≠ 0)
    (last : signed32 (readLE m (sp + 52) 4) = (pos : Int))
    (cursor : signed32 (readLE m (sp + 116) 4) = (next : Int))
    (srcSlot : readLE m (sp + 200) 8 = src) (capSlot : readLE m (sp + 216) 8 = word cap)
    (lenSlot : readLE m (sp + 56) 8 = word len) (roomSlot : readLE m (sp + 64) 8 = word size)
    (order : pos ≤ next) (inside : next ≤ size) (room : len ≤ pos) (fits : size ≤ cap)
    (fit : cap < 2 ^ 63) (small : size < 2 ^ 31) :
    CheckedArrives p ⟨btcdRV64RemoveOpcodeRawBase + 300, r, m⟩ (fun t =>
      t.pc = btcdRV64MemmoveTrampolineBase ∧ t.regs 1 = btcdRV64RemoveOpcodeRawBase + 412 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = buf + word len ∧
      t.regs 11 = src + word (if pos < cap then pos else 0) ∧
      t.regs 12 = word (next - pos) ∧
      t.mem = appendSaved m sp buf size (len + (next - pos))) := by
  have total : word len + word (next - pos) = word (len + (next - pos)) := by
    rw [word, word, ← BitVec.ofNat_add]
  rv_block mapped
  rw [stack, bufSlot, ite_eq_left (by simpa using some)]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [stack, cursor_word (by omega) cursor, capSlot]
  iterate 2 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by rw [word_value (by omega), word_value (by omega)]; simp; omega)]
  rv_block mapped
  rw [stack, cursor_word (by omega) last]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by rw [word_value (by omega), word_value (by omega)]; simp; omega)]
  rv_block mapped
  rw [stack, srcSlot, lenSlot, roomSlot, word_sub order, sliceOffset (by omega) fit, total]
  iterate 3 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by rw [word_value (by omega), word_value (by omega)]; simp; omega)]
  iterate 3
    rv_block mapped 408
    simp only [stack, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, BitVec.add_comm _ _, rfl, rfl⟩

/-- Both moves return to code that reloads the output header. -/
theorem copyReturn {first : Bool}
    (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (read : Span p.readable sp 225) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (bufSlot : readLE m (sp + 176) 8 = buf) (lenSlot : readLE m (sp + 56) 8 = word len)
    (roomSlot : readLE m (sp + 64) 8 = word size)
    (cursor : signed32 (readLE m (sp + 116) 4) = (next : Int)) (small : next < 2 ^ 31) :
    CheckedArrives p ⟨btcdRV64RemoveOpcodeRawBase + (if first then 286 else 412), r, m⟩
      (Looped sp (r 27) buf (word size) (word len) next m) := by
  cases first
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte]
    rv_block mapped
    rw [stack, bufSlot, lenSlot, roomSlot]
    iterate 4 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
    rv_block mapped 158
    rw [stack, cursor_word small cursor]
    exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
      _, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Separators
