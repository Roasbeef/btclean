import BtcLean.Impl.Btcd.RiscV.Text

/-!
  # Decoding RV64 instructions independently of the load address

  A block proof can compute the instruction and its width once from the symbol
  bytes. The decoder rejects a partial final instruction even if the adjacent
  memory would supply the missing bytes.

  Checked claims:
  * At any mapped address, a successful image decode determines the next
    step of the byte-fetching RV64 machine.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV

/-- The little-endian value in a symbol at byte offset `off`, zero-padded outside it. -/
def imageWord (code : Array (BitVec 8)) (off width : Nat) : Nat :=
  (readLE (Text.text 0 code) (BitVec.ofNat 64 off) width).toNat

/-- Decode a complete instruction in the supplied symbol, returning its byte width. -/
def decodeAt (code : Array (BitVec 8)) (off : Nat) : Option (Instruction × Nat) :=
  if off + 2 ≤ code.size then
    let low := imageWord code off 2
    if low % 4 = 3 then
      if off + 4 ≤ code.size then (decode32 (imageWord code off 4)).map (·, 4)
      else none
    else (decode16 low).map (·, 2)
  else none

/-- A successful decode uses exactly two or four bytes and fits within the symbol. -/
theorem decodeAt_bounds {code : Array (BitVec 8)} {off n : Nat} {op : Instruction}
    (dec : decodeAt code off = some (op, n)) : (n = 2 ∨ n = 4) ∧ off + n ≤ code.size := by
  unfold decodeAt at dec
  split at dec
  · dsimp only at dec
    split at dec
    · split at dec
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at dec
        obtain ⟨_, _, _, rfl⟩ := dec
        exact ⟨.inr rfl, by assumption⟩
      · contradiction
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at dec
      obtain ⟨_, _, _, rfl⟩ := dec
      exact ⟨.inl rfl, by assumption⟩
  · contradiction

/-- An in-bounds read gives the same word at every load address. -/
theorem read_image {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Text.Mapped base code m) (fits : code.size ≤ 2 ^ 64)
    (off width : Nat) (bound : off + width ≤ code.size) :
    readLE m (base + BitVec.ofNat 64 off) width =
      readLE (Text.text 0 code) (BitVec.ofNat 64 off) width := by
  induction width with
  | zero => rfl
  | succ n ih =>
    have i : off + n < code.size := by omega
    have small : off + n < 18446744073709551616 := lt_of_lt_of_le i fits
    rw [readLE, readLE, ih (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      mapped (off + n) i]
    simp [Text.text, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, i]

/-- Fetch an instruction from memory, respecting the two low width bits. -/
def fetch (s : State) : Option (Instruction × Nat) :=
  let h := (readLE s.mem s.pc 2).toNat
  if h % 4 = 3 then (decode32 (readLE s.mem s.pc 4).toNat).map (·, 4)
  else (decode16 h).map (·, 2)

/-- Executing the instruction fetched from memory gives exactly the original step. -/
theorem step_eq_fetch (s : State) :
    step s = (fetch s).map (fun pair => execute pair.1 pair.2 s) := by
  simp only [step, fetch]
  split <;> simp [Function.comp_def]

/-- Fetching from a mapped symbol recovers the decoded operation and width. -/
theorem fetch_of_decodeAt {base : Word} {code : Array (BitVec 8)} {m : Memory}
    {off n : Nat} {op : Instruction} (mapped : Text.Mapped base code m)
    (fits : code.size ≤ 2 ^ 64) (decoded : decodeAt code off = some (op, n))
    (r : Nat → Word) :
    fetch ⟨base + BitVec.ofNat 64 off, r, m⟩ = some (op, n) := by
  unfold decodeAt at decoded
  split at decoded
  · rename_i bound
    simp only [fetch, read_image mapped fits off 2 bound]
    unfold imageWord at decoded
    dsimp only at decoded
    split at decoded
    · rename_i wide
      split at decoded
      · rename_i bound4
        rw [ite_eq_left wide, read_image mapped fits off 4 bound4]
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at decoded
        obtain ⟨_, h, rfl, rfl⟩ := decoded
        rw [h]
        rfl
      · contradiction
    · rename_i narrow
      rw [ite_eq_right narrow]
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at decoded
      obtain ⟨_, h, rfl, rfl⟩ := decoded
      rw [h]
      rfl
  · contradiction

/-- Loading the symbol at any base and fetching at a successfully decoded
offset executes exactly that instruction with the width returned by the decoder. -/
theorem step_of_decodeAt {base : Word} {code : Array (BitVec 8)} {m : Memory}
    {off n : Nat} {op : Instruction} (mapped : Text.Mapped base code m)
    (fits : code.size ≤ 2 ^ 64) (decoded : decodeAt code off = some (op, n))
    (r : Nat → Word) :
    step ⟨base + BitVec.ofNat 64 off, r, m⟩ =
      some (execute op n ⟨base + BitVec.ofNat 64 off, r, m⟩) := by
  rw [step_eq_fetch, fetch_of_decodeAt mapped fits decoded]
  rfl

end BtcLean.Impl.ISA.RV64
