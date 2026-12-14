import BtcLean.Impl.ISA.X86.GetOpPayload

/-!
  # GetScriptOp length fields on x86-64

  The one-byte case advances the iterator before loading the length.
  The two- and four-byte cases load first. Disjointness from the script
  ensures both orders see the original bytes.

  Checked claims:
  * Each partial header stops with the cursor just past the opcode.
  * Each complete header supplies the actual memory length to the
    shared payload comparison, even when the payload itself is short.
  * With a permission map each length load stays inside the script
    and each cursor advance targets the writable iterator.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Prefix)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 8192

variable {vec base p stop fs : Word} {w : Area} {m heap : Memory}
  {tail : List UInt8} {op : UInt8} {k : Nat}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem narrow (v : Word) (h : v.toNat < 2 ^ 32) :
    (v.truncate 32).zeroExtend 64 = word v.toNat := by
  simp only [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] at *
  simpa [word] using low h

private theorem width_one {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (access : Need mode (fun a => ParseAccess a w p (0x4c :: tail).length))
    (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop (0x4c :: tail))
    (held : HeldAt vec w r) (fields : w.Fields m heap (p + 1) 0xff)
    (code : r 14 = word (0x4c : UInt8).toNat) (atOp : r 2 = p)
    (last : r 0 = stop) (remaining : r 1 = stop - (p + 1)) :
    ArrivesWith mode ⟨base + 512, r, f, heap, fs⟩ (Parsed vec base w fs m p (0x4c :: tail)) := by
  have kind : Prefix 0x4c 1 := .inl ⟨rfl, rfl⟩
  have view : ScriptRange heap (p + 1) stop tail :=
    (layout.view fields.1).drop (k := 1) (by simp)
  have hm := layout.mapped fields.1
  x86_block hm
  rw [remaining, view.signed]
  by_cases fit : 1 ≤ tail.length
  · rw [decide_eq_false (show ¬ (tail.length : Int) ≤ 0 by omega),
      ite_eq_right (by decide : false ≠ true)]
    x86_block hm
    simp only [zeroAdd, addZero, held.2.1, atOp]
    refine ⟨fun a h => (access a h).advance, ?_⟩
    have advanced := fields.advance layout.1 (p + 2)
    have image := layout.mapped advanced.1
    have fresh := (layout.view advanced.1).drop (k := 1) (by simp)
    have info := Payload.prefixed fresh kind fit
    x86_block image
    simp only [zeroAdd, atOp]
    refine ⟨fun a h => (access a h).script.field 1 1 (by simpa using fit), ?_⟩
    refine parsePayloadWithAccess (k := 1) ex access _ _ layout held advanced
      (fun _ => by decide) info code rfl last ?_
    simp [put, word]
  · rw [decide_eq_true (show (tail.length : Int) ≤ 0 by omega), ite_eq_left rfl]
    exact rejectAtWithAccess ex _ _ layout held fields (ReadResult.short kind (by omega))

private theorem width_two {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (access : Need mode (fun a => ParseAccess a w p (0x4d :: tail).length))
    (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop (0x4d :: tail))
    (held : HeldAt vec w r) (fields : w.Fields m heap (p + 1) 0xff)
    (code : r 14 = word (0x4d : UInt8).toNat) (atOp : r 2 = p)
    (last : r 0 = stop) (remaining : r 1 = stop - (p + 1)) :
    ArrivesWith mode ⟨base + 544, r, f, heap, fs⟩ (Parsed vec base w fs m p (0x4d :: tail)) := by
  have kind : Prefix 0x4d 2 := .inr <| .inl ⟨rfl, rfl⟩
  have view : ScriptRange heap (p + 1) stop tail :=
    (layout.view fields.1).drop (k := 1) (by simp)
  have hm := layout.mapped fields.1
  x86_block hm
  rw [remaining, view.signed]
  change ArrivesWith mode ⟨(if decide ((tail.length : Int) ≤ 1) then _ else _), _, _, _, _⟩ _
  by_cases fit : 2 ≤ tail.length
  · rw [decide_eq_false (show ¬ (tail.length : Int) ≤ 1 by omega),
      ite_eq_right (by decide : false ≠ true)]
    x86_block hm
    simp only [zeroAdd, addZero, held.2.1, atOp]
    refine ⟨fun a h => (access a h).script.field 1 2 (by simpa using fit),
      fun a h => (access a h).advance, ?_⟩
    have advanced := fields.advance layout.1 (p + 3)
    have image := layout.mapped advanced.1
    have info := Payload.prefixed view kind fit
    x86_block image
    refine parsePayloadWithAccess (k := 2) ex access _ _ layout held advanced
      (fun _ => by decide) info code rfl last ?_
    simp [put, word]
  · rw [decide_eq_true (show (tail.length : Int) ≤ 1 by omega), ite_eq_left rfl]
    exact rejectAtWithAccess ex _ _ layout held fields (ReadResult.short kind (by omega))

private theorem width_four {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (access : Need mode (fun a => ParseAccess a w p (0x4e :: tail).length))
    (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop (0x4e :: tail))
    (held : HeldAt vec w r) (fields : w.Fields m heap (p + 1) 0xff)
    (code : r 14 = word (0x4e : UInt8).toNat) (atOp : r 2 = p)
    (last : r 0 = stop) (remaining : r 1 = stop - (p + 1)) :
    ArrivesWith mode ⟨base + 314, r, f, heap, fs⟩ (Parsed vec base w fs m p (0x4e :: tail)) := by
  have kind : Prefix 0x4e 4 := .inr <| .inr ⟨rfl, rfl⟩
  have view : ScriptRange heap (p + 1) stop tail :=
    (layout.view fields.1).drop (k := 1) (by simp)
  have hm := layout.mapped fields.1
  x86_block hm
  rw [remaining, view.signed]
  change ArrivesWith mode ⟨(if decide (3 < (tail.length : Int)) then _ else _), _, _, _, _⟩ _
  by_cases fit : 4 ≤ tail.length
  · rw [decide_eq_true (show 3 < (tail.length : Int) by omega), ite_eq_left rfl]
    x86_block hm
    simp only [zeroAdd, addZero, held.2.1, atOp]
    refine ⟨fun a h => (access a h).script.field 1 4 (by simpa using fit),
      fun a h => (access a h).advance, ?_⟩
    have advanced := fields.advance layout.1 (p + 5)
    have image := layout.mapped advanced.1
    have info := Payload.prefixed view kind fit
    x86_block image
    refine parsePayloadWithAccess (k := 4) ex access _ _ layout held advanced
      (fun _ => by decide) info code rfl last ?_
    exact narrow _ info.2.2.1
  · rw [decide_eq_false (show ¬ 3 < (tail.length : Int) by omega),
      ite_eq_right (by decide : false ≠ true)]
    x86_block hm 320
    exact rejectAtWithAccess ex _ _ layout held fields (ReadResult.short kind (by omega))

/-- For each PUSHDATA opcode the comparison establishes read access
to the entire length before the first load. A short field returns
without advancing past the opcode. -/
theorem parsePrefixedWithAccess {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64GetOp.size))
    (access : Need mode (fun a => ParseAccess a w p (op :: tail).length))
    (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop (op :: tail))
    (held : HeldAt vec w r) (fields : w.Fields m heap (p + 1) 0xff)
    (code : r 14 = word op.toNat) (atOp : r 2 = p) (atField : r 13 = p + 1)
    (last : r 0 = stop) (kind : Prefix op k) :
    ArrivesWith mode ⟨base + 288, r, f, heap, fs⟩ (Parsed vec base w fs m p (op :: tail)) := by
  have hm := layout.mapped fields.1
  x86_block hm
  rw [code, last, atField]
  rcases kind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_left (by decide)]
    exact width_one ex access _ _ layout held fields code atOp last rfl
  · rw [ite_eq_right (by decide)]
    x86_block hm
    rw [code, ite_eq_left (by decide)]
    exact width_two ex access _ _ layout held fields code atOp last rfl
  · rw [ite_eq_right (by decide)]
    x86_block hm
    rw [code, ite_eq_right (by decide)]
    exact width_four ex access _ _ layout held fields code atOp last rfl

/-- Every PUSHDATA width checks its whole field before advancing.
A complete field supplies the next length directly from script bytes. -/
theorem parsePrefixed (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop (op :: tail))
    (held : HeldAt vec w r) (fields : w.Fields m heap (p + 1) 0xff)
    (code : r 14 = word op.toNat) (atOp : r 2 = p) (atField : r 13 = p + 1)
    (last : r 0 = stop) (kind : Prefix op k) :
    Arrives ⟨base + 288, r, f, heap, fs⟩ (Parsed vec base w fs m p (op :: tail)) :=
  parsePrefixedWithAccess (mode := none) (by simp [Need]) (by simp [Need])
    r f layout held fields code atOp atField last kind

/-- Every PUSHDATA width checks its whole field before advancing.
A complete field supplies the next length directly from script bytes. -/
theorem prefixed (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop (op :: tail))
    (held : Held w r) (fields : w.Fields m heap (p + 1) 0xff)
    (code : r 14 = word op.toNat) (atOp : r 2 = p) (atField : r 13 = p + 1)
    (last : r 0 = stop) (kind : Prefix op k) :
    Arrives ⟨base + 288, r, f, heap, fs⟩ (Done base w fs m p (op :: tail)) := by
  exact withoutCopy (parsePrefixed _ _ layout held fields code atOp atField last kind)

end BtcLean.Impl.ISA.X86.GetOp
