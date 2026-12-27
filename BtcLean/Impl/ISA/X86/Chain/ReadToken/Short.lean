import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes
import BtcLean.Impl.ISA.X86.Chain.ReadToken.Ends
import BtcLean.Impl.ISA.X86.Chain.ReadToken.Fill

/-!
  # The copy of the data in Core's script reader on x86-64

  Checked claims:
  * `readShort`: data that fit the block of the vector go into that block.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ByteVector BytesAt Since Unused add_sub_cancel_word changes_copy
  changes_frozen changes_parts ends_apart owned_slice sext_word taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {r u : Nat → Word}
  {g : Flags} {ptr b src : Word} {c : Nat} {old bytes data : List UInt8} {m heap : Memory}

/-- The vector has the data. The memory was `m` at the start. -/
def ReadFilled (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word) (b : Word)
    (c : Nat) (data : List UInt8) (m : Memory) (src : Word) (u q : Nat → Word) (out : Memory) :
    Prop :=
  ReadRegs r q ∧ ReadFrame p fs r m out ∧ q 13 = src ∧ q 14 = u 14 ∧ q 15 = u 15 ∧
    ∃ d e gone, ByteVector (user p) H (r 1) data d e out ∧
      Since H gone (readRanges r b c) data.length m out ∧ (∀ g ∈ gone, g = (b, c) ∧ 0 < c) ∧
      ((d = b ∧ e = c) ∨ Unused H m (d, e))

set_option maxRecDepth 65536 in
/-- The data fit the block of the vector. -/
theorem readShort (host : Host p lib fs) (site : ReadSite p H r ptr b c old bytes m)
    (frame : ReadFrame p fs r m heap) (regs : ReadRegs r u)
    (since : Since H [] [(r 7, 8), (r 2, 4), (r 1, 24), (r 4 - 4200#64, 4200)] 0 m heap)
    (vector : ByteVector (user p) H (r 1) [] b c heap) (cur : readLE heap (r 7) 8 = src)
    (u13 : u 13 = src) (u1 : u 1 = BitVec.ofNat 64 data.length)
    (u15 : u 15 = BitVec.ofNat 64 data.length) (source : BytesAt (user p) src data heap)
    (fits : data.length ≤ c) :
    Leads p lib ⟨coreAMD64GetScriptOpBase + 165#64, u, g, heap, fs⟩
      (Reached (coreAMD64GetScriptOpBase + 262#64) fs (ReadFilled p H fs r b c data m src u)) := by
  have ⟨link, df, stack, top, stackTaken, cursor, cursorTaken, opcode, opcodeTaken, object,
    objectTaken, text, small, vector0, offCursor, offOpcode, offObject, offBlock, one, two, three,
    blockCursor, blockOpcode, blockObject, at_, stop⟩ := site
  have ⟨u4, u5, u12, u3, df'⟩ := regs
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨first, last, edge, _, room, wrap, own, live, _⟩ := vector
  replace own : Owned (reads p) (writes p) 1 (b, c) := own
  have limit : c < 2 ^ 31 := lt_of_le_of_lt room (by decide)
  have code' := frame.code .getScriptOp
  rw [List.length_nil, show b + BitVec.ofNat 64 0 = b from BitVec.add_zero b] at last
  x_run code' 262 384 570
  rw [add_sub_cancel_word, sext_word (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  have ready (q : Nat → Word) (out : Memory) (hq : ReadRegs r q) (h13 : q 13 = src)
      (h14 : q 14 = u 14) (h15 : q 15 = u 15) (stores : Changes [(r 1, 24), (b, c)] heap out)
      (vec : ByteVector (user p) H (r 1) data b c out) :
      ReadFilled p H fs r b c data m src u q out := by
    have own' : ∀ q ∈ [(r 1, 24), (b, c)], H.Owned heap q.1 q.2 := by
      simpa using ⟨since.owned objectTaken, vector.taken⟩
    have same := changes_frozen (p := user p) stores (by simpa using ⟨object.write, own.write⟩)
    refine ⟨hq, frame.copied host same (changes_copy stores ?_), h13, h14, h15, b, c, [], vec, ?_,
      by simp, .inl ⟨rfl, rfl⟩⟩
    · simpa using ⟨by region, offBlock.symm.mono_right (by region)⟩
    · refine ((since.parts (T := readRanges r b c) ?_).trans
        ((Since.changes stores own').parts (T := readRanges r b c) ?_) (by simp) fun q mem =>
          .inl ⟨q, mem, .refl⟩).less (Nat.zero_le _)
      · intro q mem
        exact ⟨q, by revert mem; simp [readRanges]; tauto, .refl⟩
      · intro q mem
        exact ⟨q, by revert mem; simp [readRanges]; tauto, .refl⟩
  x_run code' 262 384 570
  rw [toNat_small (by omega)]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have some : 0 < data.length := yes
    x_run code' 640 254
    x_run code' 640 254
    refine leads_branch (fun yes => absurd yes.symm (ends_apart some (by omega))) fun _ => ?_
    have inside := owned_slice own (o := 0) (k := data.length) (by omega)
    rw [BitVec.add_zero] at inside
    x_run code' 640
    refine from_there (readFill (v := u) some frame.code source inside (by omega)
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) fun w g out ⟨changes, spelled, w0, w9, w8, w1, df, kept⟩ => ?_
    iterate 5 x_fact
    · x_keeps
    have part : Part (b, data.length) (b, c) := .head fits
    have copy : Copy heap out (r 1) (r 1) 24 :=
      changes_copy changes (by simpa using blockObject.mono part)
    have same := changes_frozen (p := user p) changes (by simpa using inside.write)
    have code' := frame.code.frozen same .getScriptOp
    x_run code' 262
    refine leads_pause (known := fun fin => Changes [(r 1 + 8#64, 8)] out fin ∧
      readLE fin (r 1 + 8#64) 8 = b + BitVec.ofNat 64 data.length)
      ⟨by region, by x_fact⟩ ?_
    rintro fin ⟨last', stored⟩
    have keep' : Copy out fin b b data.length := changes_copy last' (by
      simpa using (blockObject.symm.mono (by region)).mono_right part)
    have all : Changes [(r 1, 24), (b, c)] heap fin :=
      (changes_parts changes (by simpa using .inr part)).trans
        (changes_parts last' (by simpa using .inl (by region)))
    refine reached (ready _ _ ?_ ?_ ?_ ?_ all ⟨?_, stored, ?_, fits, room, wrap, own, ?_, ?_⟩)
    · constructor <;> x_fact
    · x_fact
    · x_fact
    · x_fact
    · x_fact
    · x_fact
    · rw [(Heap.same all (by simpa using ⟨since.owned objectTaken, vector.taken⟩)).2.1]
      exact live
    · exact spelled.copied keep'
  · have none : data.length = 0 := Nat.eq_zero_of_not_pos no
    obtain rfl := List.eq_nil_of_length_eq_zero none
    rw [List.length_nil, BitVec.add_zero]
    x_run code' 262
    x_run code' 262
    x_run code' 262
    refine reached (ready _ _ ?_ ?_ ?_ ?_ (fun _ _ => rfl) vector)
    · constructor <;> x_fact
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
