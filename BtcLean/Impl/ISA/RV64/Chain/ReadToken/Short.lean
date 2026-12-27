import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Done
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Fill
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Regs
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Saved
import BtcLean.Impl.ISA.RV64.Chain.SinceAfter

/-!
  # The copy of the data in Core's script reader

  Checked claims:
  * `readShort`: data that fit the block of the vector go into that block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {ptr b cell d : Word} {c e : Nat} {old bytes data : List UInt8} {m mid heap : Memory}
  {gone : List (Word × Nat)}

/-- The vector has the data. The memory was `m` at the start. -/
def ReadFilled (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (r : Nat → Word)
    (b : Word) (c : Nat) (data : List UInt8) (m : Memory) (u q : Nat → Word) (out : Memory) :
    Prop :=
  ReadRegs cell r q ∧ ReadSaved p lib cell r out ∧ q 9 = u 9 ∧ q 19 = u 19 ∧ q 20 = u 20 ∧
    ∃ d e gone, ByteVector p H (r 13) data d e out ∧
      Since H gone (readRanges r b c) data.length m out ∧ (∀ g ∈ gone, g = (b, c) ∧ 0 < c) ∧
      ((d = b ∧ e = c) ∨ Unused H m (d, e))

/-- A small number survives a round trip through 32 bits. -/
theorem sext_word {n : Nat} (small : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  rw [show BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega]
  exact signed_small small

/-- Only an empty range ends at its start. -/
theorem ends_apart {n : Nat} (some : 0 < n) (small : n < 2 ^ 64) :
    ¬b + BitVec.ofNat 64 n = b := fun eq => by
  have := offsets_ne (b := b) some small
  rw [BitVec.add_zero] at this
  exact this eq.symm

set_option maxRecDepth 65536 in
/-- The data fit the block of the vector. -/
theorem readShort {src : Word} (site : ReadSite p H r ptr b c old bytes m)
    (saved : ReadSaved p lib cell r heap) (regs : ReadRegs cell r u)
    (since : Since H [] [(r 10, 8), (r 12, 4), (r 13, 24), (r 2 - 4208#64, 4208)] 0 m heap)
    (vector : ByteVector p H (r 13) [] b c heap) (cur : readLE heap (r 10) 8 = src)
    (u9 : u 9 = src) (u14 : u 14 = BitVec.ofNat 64 data.length)
    (u20 : u 20 = BitVec.ofNat 64 data.length) (source : BytesAt p src data heap)
    (fits : data.length ≤ c) :
    Leads p lib ⟨coreRV64GetScriptOpBase + 118#64, u, heap⟩
      (Reached (coreRV64GetScriptOpBase + 182#64) (ReadFilled p lib H cell r b c data m u)) := by
  obtain ⟨link, stack, stackTaken, cursor, cursorTaken, opcode, opcodeTaken, object, objectTaken,
    text, small, vector0, offCursor, offOpcode, offObject, offBlock, one, two, three, blockCursor,
    blockOpcode, blockObject, at_, stop⟩ := site
  obtain ⟨u2, u8, u12, u13, u18, kept⟩ := id regs
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
  obtain ⟨first, last, edge, _, room, wrap, own, live, _⟩ := id vector
  have limit : c < 2 ^ 31 := lt_of_le_of_lt room (by decide)
  have code' := saved.code .getScriptOp
  rw [List.length_nil, show b + BitVec.ofNat 64 0 = b from BitVec.add_zero b] at last
  rv_run code' 182 300 492
  rw [add_sub_cancel_word, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  rv_run code' 182 300 492
  rw [BitVec.sub_self]
  rw [sext_word (by omega)]
  have codeAt := fun _ : Unit => saved.code
  have ready (q : Nat → Word) (out : Memory) (hq : ReadRegs cell r q)
      (h9 : q 9 = u 9) (h19 : q 19 = u 19) (h20 : q 20 = u 20) (stores : Changes
        [(r 13, 24), (b, c)] heap out) (vec : ByteVector p H (r 13) data b c out) :
      ReadFilled p lib H cell r b c data m u q out := by
    have own' : ∀ q ∈ [(r 13, 24), (b, c)], H.Owned heap q.1 q.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨since.owned objectTaken, vector.taken⟩
    have same := changes_frozen (p := p) stores (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨object.write, own.write⟩)
    refine ⟨hq, saved.copied (saved.host.frozen same) (saved.code.frozen same)
      (changes_copy stores ?_) (fixed_copy same guardFixed), h9, h19, h20, b, c, [], vec, ?_,
      by simp, .inl ⟨rfl, rfl⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by region, offBlock.symm.mono_right (by region)⟩
    · refine ((since.parts (T := readRanges r b c) ?_).trans
        ((Since.changes stores own').parts (T := readRanges r b c) ?_) (by simp) fun q mem =>
          .inl ⟨q, mem, .refl⟩).less (Nat.zero_le _)
      · intro q mem
        exact ⟨q, by revert mem; simp [readRanges]; tauto, .refl⟩
      · intro q mem
        exact ⟨q, by revert mem; simp [readRanges]; tauto, .refl⟩
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have some : 0 < data.length := by
      rw [toNat_small (a := data.length) (by omega)] at yes
      exact yes
    rv_run code' 182 300 492
    rw [show 0#64 >>> 32 = 0#64 by decide, BitVec.add_zero, BitVec.add_zero]
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    rv_run code' 182 300 492
    refine leads_branch (fun yes => absurd yes (ends_apart some (by omega))) fun _ => ?_
    rw [BitVec.add_comm (BitVec.ofNat 64 data.length) b]
    have start (a : Word) : a = a + BitVec.ofNat 64 0 := (BitVec.add_zero a).symm
    have inside := owned_slice own (o := 0) (k := data.length) (by omega)
    rw [← start] at inside
    obtain ⟨j, more⟩ : ∃ j, 0 + (j + 1) = data.length := ⟨data.length - 1, by omega⟩
    refine (readFill (i := 0) more (codeAt ()) source inside (by omega) written_zero
      (by rw [← start]; rv_fact) (by rw [← start]; rv_fact) (by rv_fact)).bind ?_
    rintro ⟨_, q, out⟩ ⟨pc, changes, written, fixed⟩
    dsimp only at pc changes written fixed
    subst pc
    have same := changes_frozen (p := p) changes (by simpa using inside.write)
    have code' := (codeAt ()).frozen same .getScriptOp
    have fixed' := fixed
    simp only [loopKept] at fixed'
    rv_run code' 182 300 492
    refine leads_pause (known := fun fin => Changes [(r 13 + 8#64, 8)] out fin ∧
      readLE fin (r 13 + 8#64) 8 = b + BitVec.ofNat 64 data.length)
      ⟨by region, by rv_fact⟩ ?_
    rintro fin ⟨last', stored⟩
    have part : Part (b, data.length) (b, c) := .head fits
    have copy : Copy heap out (r 13) (r 13) 24 :=
      changes_copy changes (by simpa using blockObject.mono part)
    have keep' : Copy out fin b b data.length := changes_copy last' (by
      simpa using (blockObject.symm.mono (by region)).mono_right part)
    have all : Changes [(r 13, 24), (b, c)] heap fin := by
      refine Changes.trans (changes_parts changes ?_) (changes_parts last' ?_)
      · simpa using .inr part
      · simpa using .inl (by region)
    have own' : ∀ q ∈ [(r 13, 24), (b, c)], H.Owned heap q.1 q.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨since.owned objectTaken, vector.taken⟩
    refine reached (ready _ _ ?_ ?_ ?_ ?_ all ⟨?_, stored, ?_, fits, room, wrap, own, ?_, ?_⟩)
    · constructor <;> rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rw [(Heap.same all own').2.1]
      exact live
    · intro i lt
      rw [keep' i lt]
      exact written i lt lt
  · have none : data.length = 0 := by
      rw [toNat_small (a := data.length) (by omega)] at no
      exact Nat.eq_zero_of_not_pos no
    rw [none]
    rv_run code' 182 300 492
    rv_run code' 182 300 492
    obtain rfl := List.eq_nil_of_length_eq_zero none
    refine reached (ready _ _ ?_ (by rv_fact) (by rv_fact) (by rv_fact) (fun _ _ => rfl) vector)
    constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain
