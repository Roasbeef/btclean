import BtcLean.Impl.ISA.Core.ScriptRange
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Site

/-!
  # The result of Core's script reader

  The reader puts the data of the token into the caller's vector. If the block
  of the vector is too small, the vector gets a new one, and the old one goes
  back to the allocator.

  Checked claims:
  * `payload_bytes`: the data of a token are a readable string in the script.
  * `TokenRead.keeps`: other bytes in use keep their values.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open BtcLean.Script
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {r : Nat → Word}
  {ptr b d value : Word} {c e : Nat} {bytes data : List UInt8} {m mid heap : Memory}
  {gone : List (Word × Nat)}

/-- The data of the first token, or nothing if there is no token. -/
def tokenData (bytes : List UInt8) : List UInt8 :=
  match Scan.read bytes with
  | some (t, _) => t.data
  | none => []

/-- The data and the opcode are a part of the bytes that the token takes. -/
theorem tokenData_length {t : Script.Token} {rest : List UInt8}
    (h : Scan.read bytes = some (t, rest)) :
    (tokenData bytes).length + rest.length + 1 ≤ bytes.length := by
  unfold tokenData
  rw [h]
  cases bytes with
  | nil => cases h
  | cons op tail =>
    obtain ⟨_, _, _, size⟩ := Script.Token.read_consumes (op := op) (bytes := tail) h
    unfold Script.Token.byteSize at size
    dsimp only
    omega

/-- An opcode behind the pushes has no data. -/
theorem single_data {op : UInt8} {tail : List UInt8} {t : Token} {rest : List UInt8}
    (large : 78 < op.toNat) (eq : Scan.read (op :: tail) = some (t, rest)) : t.data = [] := by
  have ne (x : UInt8) (small : x.toNat ≤ 78) : op ≠ x := by
    rintro rfl
    omega
  have zero : Token.lengthFieldSize op = 0 := by
    simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide), ne 0x4e (by decide)]
  have decoded : decodeBitVecLE (Token.lengthFieldSize op) tail = some (0, tail) := by
    rw [zero]
    rfl
  have parsed : Token.read op tail = some (⟨op, []⟩, tail) := by
    simp [Token.read, decoded, Token.directPushLength, show ¬ op.toNat ≤ 75 by omega]
  rw [Scan.read, parsed] at eq
  cases eq
  rfl

/-- The bytes behind the length are a readable string. -/
theorem payload_bytes {op : UInt8} {tail : List UInt8} {k n : Nat}
    (text : BytesAt p ptr bytes mid) (shape : bytes = op :: tail) (short : k ≤ tail.length)
    (fits : n ≤ (tail.drop k).length) :
    BytesAt p (ptr + BitVec.ofNat 64 (1 + k)) ((tail.drop k).take n) mid := by
  subst shape
  have count : ((tail.drop k).take n).length = n := by
    rw [List.length_take, Nat.min_eq_left fits]
  rw [List.length_drop] at fits
  obtain ⟨given, room, same⟩ := text
  rw [List.length_cons] at given room
  refine ⟨?_, ?_, fun i lt => ?_⟩
  · rw [count]
    exact ⟨shown_slice given.shown (by omega), fun x hit => given.fixed x
      (part_slice (by omega) x hit)⟩
  · rw [count, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [count] at lt
    have := same (1 + k + i) (by rw [List.length_cons]; omega)
    rw [BitVec.add_assoc, word, ← BitVec.ofNat_add]
    refine this.trans (congrArg UInt8.toBitVec ?_)
    rw [List.getElem_take, List.getElem_drop]
    simp only [show 1 + k + i = (k + i) + 1 by omega, List.getElem_cons_succ]

/-- The reader has returned `value`. The vector has the bytes `data` in the
block at `d`, which has room for `e` bytes. -/
structure TokenRead (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (ptr b : Word) (c : Nat)
    (bytes : List UInt8) (m : Memory) (data : List UInt8) (d : Word) (e : Nat)
    (gone : List (Word × Nat)) (value : Word) (heap : Memory) : Prop where
  /-- The vector. -/
  vector : ByteVector p H (r 13) data d e heap
  /-- The effect on other memory. -/
  step : Since H gone (readRanges r b c) data.length m heap
  /-- At most the old block has gone back to the allocator. -/
  gone : ∀ g ∈ gone, g = (b, c) ∧ 0 < c
  /-- The vector has its old block or a new one. -/
  block : (d = b ∧ e = c) ∨ Unused H m (d, e)
  /-- The data are those of the token. -/
  token : data = tokenData bytes
  /-- The cursor, the opcode and the result. -/
  read : Core.ReadResult bytes ptr (readLE heap (r 10) 8) (readLE heap (r 12) 4) value

/-- Other bytes in use keep their values. -/
theorem TokenRead.keeps (h : TokenRead p H r ptr b c bytes m data d e gone value heap) :
    H.Keeps (readRanges r b c) m heap := by
  refine h.step.keeps.parts fun q mem => ?_
  rcases List.mem_append.mp mem with mem | mem
  · exact ⟨(b, c), by simp [readRanges], (h.gone q mem).1 ▸ .refl⟩
  · exact ⟨q, mem, .refl⟩

end BtcLean.Impl.ISA.RV64.Chain
