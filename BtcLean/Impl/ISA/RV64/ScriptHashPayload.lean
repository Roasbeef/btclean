import BtcLean.Impl.ISA.RV64.ExecutePushItems
import BtcLean.Impl.ISA.Spend.PushToken

/-!
  # The slice of a pushed item in its script on RV64

  Checked claims:
  * A pushed item lies inside its script, so it is an input of the loop. Its
    length fits the capacity of its slice.
  * If its bytes parse, it can be run as a script.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word sliceBase sliceCapacity payloadBase_eq record OutsideTables)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine

variable {p : Permissions} {live I : Word → Prop} {m out : Memory} {old g main data cap : Word}
  {bytes rest : List UInt8} {token : Script.Token} {d pos : Nat}

/-- The slice of a pushed item. -/
theorem payload (item : PushItem p live m old main data d pos cap.toNat token out)
    (script : ParseInput p I m old g data cap bytes) (inside : pos < bytes.length)
    (parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    ∃ (ptr : Word) (room : Nat),
      SliceAt out (StackPush.slot main d) ptr (word token.data.length) (word room) ∧
      Span I ptr token.data.length ∧ Span p.readable ptr token.data.length ∧
      (∀ i (hi : i < token.data.length), m (ptr + word i) = token.data[i].toBitVec) ∧
      (token.data.length ≤ room ∧ room < 2 ^ 63) ∧
      (0 < token.data.length → ∃ off, ptr = data + word off ∧
        off + token.data.length ≤ bytes.length) := by
  obtain ⟨header, _, view⟩ := item
  refine ⟨sliceBase data pos cap.toNat token.opcode,
    (sliceCapacity pos cap.toNat token.opcode).toNat, by simpa [word] using header, ?_⟩
  have size := (Script.Token.read_consumes parsed).2.2.2
  rw [List.length_cons, List.length_drop, Script.Token.byteSize] at size
  have fit := script.fits
  have limit := script.limit
  by_cases one : OpcodeTable.width token.opcode = 1
  · have read := parsed
    rw [(Script.Token.read_consumes parsed).1] at one
    rw [OpcodeTable.read_of_width_one _ _ one] at read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
    have none_ (P : Word → Prop) (b : Word) : Span P b 0 :=
      ⟨by have := b.isLt; omega, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    refine ⟨none_ _ _, none_ _ _, fun i hi => absurd hi (Nat.not_lt_zero i), ⟨Nat.zero_le _, ?_⟩,
      fun some_ => absurd some_ (Nat.lt_irrefl 0)⟩
    rw [sliceCapacity, ite_eq_left one]
    decide
  have full : pos + 1 + Script.Token.lengthFieldSize token.opcode + token.data.length ≤
      bytes.length := by omega
  have capacity : (sliceCapacity pos cap.toNat token.opcode).toNat =
      cap.toNat - (pos + 1 + Script.Token.lengthFieldSize token.opcode) := by
    rw [sliceCapacity, ite_eq_right one, word, BitVec.toNat_ofNat]
    omega
  rw [capacity]
  by_cases empty : token.data.length = 0
  · have none_ (P : Word → Prop) (b : Word) : Span P b token.data.length :=
      ⟨by have := b.isLt; omega, fun i hi => absurd hi (by omega)⟩
    exact ⟨none_ _ _, none_ _ _, fun i hi => absurd hi (by omega),
      ⟨by omega, by omega⟩, fun some_ => absurd some_ (by omega)⟩
  have shown := view (by omega)
  have place : sliceBase data pos cap.toNat token.opcode =
      data + word (pos + 1 + Script.Token.lengthFieldSize token.opcode) := by
    rw [sliceBase, ite_eq_right one, payloadBase_eq (by omega)]
  refine ⟨?_, shown.access, shown.contents, ⟨by omega, by omega⟩, fun _ => ⟨_, place, full⟩⟩
  rw [place]
  exact script.backing.field _ _ full

/-- The slice of an item of a push sequence. -/
theorem itemAt {tokens : List Script.Token} {i : Nat} (seq : Spend.PushSequence bytes tokens)
    (script : ParseInput p I m old g data cap bytes)
    (items : PushItems p live m old main data cap.toNat tokens out) (hi : i < tokens.length)
    (is : tokens[i] = token) :
    ∃ (ptr : Word) (room : Nat),
      SliceAt out (StackPush.slot main i) ptr (word token.data.length) (word room) ∧
      Span I ptr token.data.length ∧ Span p.readable ptr token.data.length ∧
      (∀ i (hi : i < token.data.length), m (ptr + word i) = token.data[i].toBitVec) ∧
      (token.data.length ≤ room ∧ room < 2 ^ 63) ∧
      (0 < token.data.length → ∃ off, ptr = data + word off ∧
        off + token.data.length ≤ bytes.length) := by
  obtain ⟨lt, rest, read⟩ := seq.tokenAt hi
  subst is
  exact payload (items i hi) script lt read

/-- A part of a script that parses is a script that the engine can run. -/
theorem _root_.BtcLean.Impl.ISA.RV64.NewEngine.ParseInput.part {inner : List UInt8} {off : Nat}
    {room : Word} (h : ParseInput p I m old g data cap bytes)
    (table : ∀ op, DataAccess p.readable (record btcdRV64OpcodesBase op + 24) 8)
    (fits : off + inner.length ≤ bytes.length) (some_ : 0 < inner.length)
    (contents : ∀ i (hi : i < inner.length), m (data + word off + word i) = inner[i].toBitVec)
    (size : inner.length ≤ room.toNat) (limit : room.toNat < 2 ^ 63)
    (valid : Spend.Parses inner) :
    ParseInput p I m old g (data + word off) room inner := by
  have first := h.access.lookup 0 (by omega)
  have part {a : Word} {n : Nat}
      (out : OutsideTables a n data bytes.length btcdRV64Slot btcdRV64OpcodesBase
        btcdRV64SuccessBase) :
      OutsideTables a n (data + word off) inner.length btcdRV64Slot btcdRV64OpcodesBase
        btcdRV64SuccessBase :=
    ⟨out.1.field off _ fits, out.2⟩
  exact {
    access := { h.access with
      tables := part h.access.tables
      spill := part h.access.spill
      lookup := fun i hi => ⟨first.1, first.2.1, first.2.2.1.field off _ fits, table _⟩ }
    outside := part h.outside
    backing := h.backing.field off _ fits
    contents := contents
    fits := size
    limit := limit
    valid := valid }

end BtcLean.Impl.ISA.RV64.ScriptHash
