import BtcLean.Impl.ISA.RV64.GetOpPayload

/-!
  # GetScriptOp length fields on RV64

  The reader copies the two- and four-byte fields to SP+18 and SP+20.
  These slots are naturally aligned when SP meets the ABI alignment.
  The stores occur out of byte order. The reload must agree with the
  little-endian script field.

  Checked claims:
  * Each partial header stops with the cursor just past the opcode.
  * The stack reloads recover the length from the original
    script bytes for all complete headers.
  * The supplied map covers script bytes, scratch and iterator accesses.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Prefix word_signed)

set_option maxRecDepth 8192

variable {vec base p stop : Word} {w : Area} {m heap : Memory} {initial : Nat → Word}
  {tail : List UInt8} {op : UInt8} {k : Nat}

private theorem relative (sp a b : Word) : sp + a - (sp + b) = a - b := by
  bv_decide

private theorem half (m : Memory) (sp a : Word) :
    let hi := storeLE 1 m (sp + 19) (readLE m (a + 1) 1)
    let lo := storeLE 1 hi (sp + 18) (readLE m a 1)
    readLE lo (sp + 18) 2 = readLE m a 2 := by
  simp (config := { decide := true }) only [readLE, storeLE, BitVec.add_assoc, relative,
    ↓reduceIte]
  bv_decide

private theorem full (m : Memory) (sp a : Word) :
    let b := storeLE 1 m (sp + 21) (readLE m (a + 1) 1)
    let c := storeLE 1 b (sp + 20) (readLE m a 1)
    let d := storeLE 1 c (sp + 22) (readLE m (a + 2) 1)
    let e := storeLE 1 d (sp + 23) (readLE m (a + 3) 1)
    readLE e (sp + 20) 4 = readLE m a 4 := by
  simp (config := { decide := true }) only [readLE, storeLE, BitVec.add_assoc, relative,
    ↓reduceIte]
  bv_decide

private theorem byteShort (m : Memory) (a : Word) :
    readLE m a 1 = ((word (readLE m a 1).toNat).truncate 32).signExtend 64 := by
  rw [readByte]
  simp only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_decide

private theorem halfShort (m : Memory) (a : Word) :
    readLE m a 2 = ((word (readLE m a 2).toNat).truncate 32).signExtend 64 := by
  simp only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, readLE]
  bv_decide

private theorem width_one {mode : Option Permissions}
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (access : Need mode (fun a => ParseAccess a w p (0x4c :: tail).length))
    (r : Nat → Word)
    (layout : w.Layout base coreRV64GetOp m p stop (0x4c :: tail))
    (held : HeldAt vec w initial r) (fields : w.Fields m heap (p + 1) 0xff)
    (code : r 19 = word (0x4c : UInt8).toNat) (atOp : r 15 = p)
    (last : r 11 = stop) (remaining : r 16 = word tail.length) :
    ArrivesWith mode ⟨base + 392, r, heap⟩ (Parsed vec base w initial m p (0x4c :: tail)) := by
  have kind : Prefix 0x4c 1 := .inl ⟨rfl, rfl⟩
  have view : ScriptRange heap (p + 1) stop tail :=
    (layout.view fields.1).drop (k := 1) (by simp)
  have small := view.bound
  have hm := layout.mapped fields.1
  rv_block hm
  rw [remaining, word_signed (by omega)]
  change ArrivesWith mode ⟨(if decide ((tail.length : Int) ≤ 0) then _ else _), _, _⟩ _
  by_cases fit : 1 ≤ tail.length
  · rw [decide_eq_false (show ¬ (tail.length : Int) ≤ 0 by omega),
      ite_eq_right (by decide : false ≠ true)]
    rv_block hm
    rw [held.2.1, atOp]
    refine ⟨fun a h => (access a h).advance, ?_⟩
    have advanced := fields.advance layout.1 (p + 2)
    have image := layout.mapped advanced.1
    have fresh := (layout.view advanced.1).drop (k := 1) (by simp)
    have info := Payload.prefixed fresh kind fit
    rv_block image
    rw [atOp]
    refine ⟨fun a h => (access a h).byte 1 (by simp; omega), ?_⟩
    exact parsePayloadWithAccess (k := 1) ex access _ layout held advanced (fun _ => by decide)
      info code rfl last (byteShort _ _)
  · rw [decide_eq_true (show (tail.length : Int) ≤ 0 by omega), ite_eq_left rfl]
    exact rejectAtWithAccess ex _ layout held fields (ReadResult.short kind (by omega))

private theorem width_two {mode : Option Permissions}
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (access : Need mode (fun a => ParseAccess a w p (0x4d :: tail).length))
    (r : Nat → Word)
    (layout : w.Layout base coreRV64GetOp m p stop (0x4d :: tail))
    (held : HeldAt vec w initial r) (fields : w.Fields m heap (p + 1) 0xff)
    (code : r 19 = word (0x4d : UInt8).toNat) (atOp : r 15 = p) (atField : r 9 = p + 1)
    (last : r 11 = stop) (remaining : r 16 = word tail.length) :
    ArrivesWith mode ⟨base + 408, r, heap⟩ (Parsed vec base w initial m p (0x4d :: tail)) := by
  have kind : Prefix 0x4d 2 := .inr <| .inl ⟨rfl, rfl⟩
  have view : ScriptRange heap (p + 1) stop tail :=
    (layout.view fields.1).drop (k := 1) (by simp)
  have small := view.bound
  have hm := layout.mapped fields.1
  rv_block hm
  rw [remaining, word_signed (by omega)]
  change ArrivesWith mode ⟨(if decide ((tail.length : Int) ≤ 1) then _ else _), _, _⟩ _
  by_cases fit : 2 ≤ tail.length
  · rw [decide_eq_false (show ¬ (tail.length : Int) ≤ 1 by omega),
      ite_eq_right (by decide : false ≠ true)]
    rv_block hm
    rw [held.1, atField, atOp]
    simp only [BitVec.add_assoc]
    refine ⟨fun a h => (access a h).byte 2 (by simp; omega),
      fun a h => (access a h).byte 1 (by simp; omega),
      fun a h => (access a h).store (by decide), ?_⟩
    have hi := fields.scratch layout.1 (offset := 19) (k := 1)
      (v := readLE heap (p + (1 + 1)) 1) (by decide)
    have first := layout.mapped hi.1
    rv_block first
    rw [held.1]
    refine ⟨fun a h => (access a h).store (by decide), ?_⟩
    have lo := hi.scratch layout.1 (offset := 18) (k := 1) (v := readLE heap (p + 1) 1) (by decide)
    have second := layout.mapped lo.1
    rv_block second
    rw [held.1, held.2.1]
    refine ⟨fun a h => (access a h).half, fun a h => (access a h).advance, ?_⟩
    have advanced := lo.advance layout.1 (p + 3)
    have image := layout.mapped advanced.1
    rv_block image
    have info := Payload.prefixed view kind fit
    refine parsePayloadWithAccess (k := 2) ex access _ layout held advanced (fun _ => by decide)
      info code rfl last ?_
    have eq := (half heap w.sp (p + 1)).trans (halfShort heap (p + 1))
    simp only [BitVec.add_assoc] at eq
    exact eq
  · rw [decide_eq_true (show (tail.length : Int) ≤ 1 by omega), ite_eq_left rfl]
    exact rejectAtWithAccess ex _ layout held fields (ReadResult.short kind (by omega))

private theorem width_four {mode : Option Permissions}
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (access : Need mode (fun a => ParseAccess a w p (0x4e :: tail).length))
    (r : Nat → Word)
    (layout : w.Layout base coreRV64GetOp m p stop (0x4e :: tail))
    (held : HeldAt vec w initial r) (fields : w.Fields m heap (p + 1) 0xff)
    (code : r 19 = word (0x4e : UInt8).toNat) (atOp : r 15 = p) (atField : r 9 = p + 1)
    (last : r 11 = stop) (remaining : r 16 = word tail.length) :
    ArrivesWith mode ⟨base + 214, r, heap⟩ (Parsed vec base w initial m p (0x4e :: tail)) := by
  have kind : Prefix 0x4e 4 := .inr <| .inr ⟨rfl, rfl⟩
  have view : ScriptRange heap (p + 1) stop tail :=
    (layout.view fields.1).drop (k := 1) (by simp)
  have small := view.bound
  have hm := layout.mapped fields.1
  rv_block hm
  rw [remaining, word_signed (by omega)]
  change ArrivesWith mode ⟨(if decide (3 < (tail.length : Int)) then _ else _), _, _⟩ _
  by_cases fit : 4 ≤ tail.length
  · rw [decide_eq_true (show 3 < (tail.length : Int) by omega), ite_eq_left rfl]
    rv_block hm
    rw [held.1, atField, atOp]
    simp only [BitVec.add_assoc]
    refine ⟨fun a h => (access a h).byte 4 (by simp; omega),
      fun a h => (access a h).byte 2 (by simp; omega),
      fun a h => (access a h).byte 3 (by simp; omega),
      fun a h => (access a h).byte 1 (by simp; omega),
      fun a h => (access a h).store (by decide), ?_⟩
    have b := fields.scratch layout.1 (offset := 21) (k := 1)
      (v := readLE heap (p + (1 + 1)) 1) (by decide)
    have first := layout.mapped b.1
    rv_block first
    rw [held.1]
    refine ⟨fun a h => (access a h).store (by decide), ?_⟩
    have c := b.scratch layout.1 (offset := 20) (k := 1) (v := readLE heap (p + 1) 1) (by decide)
    have second := layout.mapped c.1
    rv_block second
    rw [held.1]
    refine ⟨fun a h => (access a h).store (by decide), ?_⟩
    have d := c.scratch layout.1 (offset := 22) (k := 1)
      (v := readLE heap (p + (1 + 2)) 1) (by decide)
    have third := layout.mapped d.1
    rv_block third
    rw [held.1]
    refine ⟨fun a h => (access a h).store (by decide), ?_⟩
    have e := d.scratch layout.1 (offset := 23) (k := 1)
      (v := readLE heap (p + (1 + 3)) 1) (by decide)
    have fourth := layout.mapped e.1
    rv_block fourth
    rw [held.1, held.2.1]
    refine ⟨fun a h => (access a h).full, fun a h => (access a h).advance, ?_⟩
    have advanced := e.advance layout.1 (p + 5)
    have image := layout.mapped advanced.1
    rv_block image
    have info := Payload.prefixed view kind fit
    refine parsePayloadWithAccess (k := 4) ex access _ layout held advanced (fun _ => by decide)
      info code rfl last ?_
    change ((readLE _ (w.sp + 20) 4).truncate 32).signExtend 64 = _
    have eq := full heap w.sp (p + 1)
    simp only [BitVec.add_assoc] at eq
    erw [eq]
    simp [word]
  · rw [decide_eq_false (show ¬ 3 < (tail.length : Int) by omega),
      ite_eq_right (by decide : false ≠ true)]
    exact rejectAtWithAccess ex _ layout held fields (ReadResult.short kind (by omega))

/-- The length field is read only when complete. The reader checks each
byte load and each aligned scratch reload when supplied a permission map. -/
theorem parsePrefixedWithAccess {mode : Option Permissions}
    (ex : Need mode (fun p => TextAccess p base coreRV64GetOp.size))
    (access : Need mode (fun a => ParseAccess a w p (op :: tail).length))
    (r : Nat → Word)
    (layout : w.Layout base coreRV64GetOp m p stop (op :: tail))
    (held : HeldAt vec w initial r) (fields : w.Fields m heap (p + 1) 0xff)
    (code : r 19 = word op.toNat) (byte : r 14 = word op.toNat)
    (atOp : r 15 = p) (atField : r 9 = p + 1) (last : r 11 = stop)
    (kind : Prefix op k) :
    ArrivesWith mode ⟨base + 194, r, heap⟩ (Parsed vec base w initial m p (op :: tail)) := by
  have hm := layout.mapped fields.1
  have view : ScriptRange heap (p + 1) stop tail :=
    (layout.view fields.1).drop (k := 1) (by simp)
  rv_block hm
  rw [byte, last, atField, view.subw]
  rcases kind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_left (by decide)]
    exact width_one ex access _ layout held fields code atOp last rfl
  · rw [ite_eq_right (by decide)]
    rv_block hm
    rw [byte, ite_eq_left (by decide)]
    exact width_two ex access _ layout held fields code atOp atField last rfl
  · rw [ite_eq_right (by decide)]
    rv_block hm
    rw [byte, ite_eq_right (by decide)]
    exact width_four ex access _ layout held fields code atOp atField last rfl

/-- The three PUSHDATA paths check their entire header and use its
little-endian value in the payload comparison. -/
theorem parsePrefixed (r : Nat → Word)
    (layout : w.Layout base coreRV64GetOp m p stop (op :: tail))
    (held : HeldAt vec w initial r) (fields : w.Fields m heap (p + 1) 0xff)
    (code : r 19 = word op.toNat) (byte : r 14 = word op.toNat)
    (atOp : r 15 = p) (atField : r 9 = p + 1) (last : r 11 = stop)
    (kind : Prefix op k) :
    Arrives ⟨base + 194, r, heap⟩ (Parsed vec base w initial m p (op :: tail)) :=
  parsePrefixedWithAccess (mode := none) (by simp [Need]) (by simp [Need])
    r layout held fields code byte atOp atField last kind

/-- The three PUSHDATA paths check their entire header and use its
little-endian value in the payload comparison. -/
theorem prefixed (r : Nat → Word)
    (layout : w.Layout base coreRV64GetOp m p stop (op :: tail))
    (held : Held w initial r) (fields : w.Fields m heap (p + 1) 0xff)
    (code : r 19 = word op.toNat) (byte : r 14 = word op.toNat)
    (atOp : r 15 = p) (atField : r 9 = p + 1) (last : r 11 = stop)
    (kind : Prefix op k) :
    Arrives ⟨base + 194, r, heap⟩ (Done base w initial m p (op :: tail)) := by
  exact withoutCopy (parsePrefixed _ layout held fields code byte atOp atField last kind)

end BtcLean.Impl.ISA.RV64.GetOp
