import BtcLean.Impl.ISA.RV64.Chain.Go.TextByte
import BtcLean.Impl.ISA.X86.Chain.BtcdNextData
import BtcLean.Impl.ISA.X86.Chain.Go.TextWord

/-!
  # btcd's script tokenizer on x86-64: pushes with a length field

  Checked claims:
  * `leads_nextField1`, `leads_nextField2`, `leads_nextField4`: the function reads the length in
    one, two or four bytes, and the tokenizer moves behind the data, or the script is too short.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now TokenizerAt Text)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- A push for an opcode `op` with a length field and this width in btcd's table. -/
def NextField (width : Word) (kind : UInt8) : Prop :=
  ∀ {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {f f₀ : Flags} {d fs : Word}
    {cap off : Nat} {script tail : List UInt8} {op : UInt8}, op = kind →
    Runtime G → TokenLibrary G → OpcodeRecords G S →
    Ready G S u start [(u 4 + 8#64, 8), (u 0, 88)] [] (G.deep + 120) (2 * G.fee) →
    Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 8) →
    Owned (reads G.p) (writes G.p) 8 (u 0, 88) →
    NextState G S u start d cap script.length off r m →
    r 0 = u 0 → r 1 = d → r 2 = 0xfaeb20#64 → r 3 = BitVec.ofNat 64 (32 * op.toNat) →
    r 6 = width → r 7 = opcodeRecord op → r 8 = BitVec.ofNat 64 cap →
    r 12 = BitVec.ofNat 64 script.length → r 13 = BitVec.ofNat 64 off →
    r 15 = BitVec.ofNat 64 off → readLE m (u 4 + 8#64) 8 = u 0 →
    Text G.base S d script → script.length < 2 ^ 31 →
    script.length ≤ cap → cap < 2 ^ 63 → script.drop off = op :: tail →
    Leads G.p G.lib ⟨0x7a0025#64, r, f, m, fs⟩ (Returned G
      ⟨btcdAMD64TokenNextBase, u, f₀, start, fs⟩
      [(u 4 + 8#64, 8), (u 0, 88)] (2 * G.fee) (NextOut G start (u 0) d cap off script))

set_option hygiene false in
/-- The code in front of the length field. -/
local macro "next_field" : tactic => `(tactic| (
    intro G S u r start m f f₀ d fs cap off script tail op kind rt lib table ready spill cells
      state at0 at1 at2 at3 at6 at7 at8 at12 at13 at15 self text small roomy big here
    have barrier := rt.flag
    have fail := @leads_nextFail3
    have data := @leads_nextData
    have pos : (script.drop off).length = tail.length + 1 := by rw [here]; rfl
    rw [List.length_drop] at pos
    have near := text.drop (n := off) (by omega)
    rw [here] at near
    replace near := near.behind
    rw [BitVec.add_assoc] at near
    obtain ⟨now, code, mid, ptr, len, space, off', err⟩ := state
    have behind : BitVec.ofNat 64 script.length - BitVec.ofNat 64 off +
        18446744073709551615#64 = BitVec.ofNat 64 tail.length := by
      rw [gap_ge (by omega), pos]
      bv_omega
    have room : BitVec.ofNat 64 cap - BitVec.ofNat 64 off + 18446744073709551615#64 =
        BitVec.ofNat 64 (cap - off - 1) := by
      rw [gap_ge (by omega)]
      bv_omega
    xgo_resume 112
    xgo_run
    rw [behind, room, toInt_small (by omega)]))

set_option hygiene false in
/-- The script is too short for the length field, by the last argument. -/
local macro "next_short " none:term:max : tactic => `(tactic| (
    refine fail (op := op) rt lib table ready spill cells ⟨now.stores (by region), code,
      by xgo_midway, by simp only [readMemory], by simp only [readMemory],
      by simp only [readMemory], by simp only [readMemory], by simp only [readMemory]⟩
      (by xtx_fact) (by xtx_fact) (by simp only [readMemory])
      (by rw [here]; simp) fun op' tail' at' => ?_
    obtain ⟨rfl, rfl⟩ := List.cons.inj (here.symm.trans at')
    exact $none))

set_option hygiene false in
/-- The field has `k` bytes and has been read. The data comes next. -/
local macro "next_value " k:num : tactic => `(tactic| (
    rw [toNat_small (by simp only [List.length_cons]; omega),
      ite_eq_right (by simp only [List.length_cons]; omega), ← value,
      gap_ge (i := script.length) (k := off) (by omega), pos,
      gap_ge (i := cap) (k := off) (by omega)]
    refine data (op := op) (k := $k) (n := field.toNat) (body := rest) rt lib table ready spill
      cells ⟨now.stores (by region), code,
      by xgo_midway, by simp only [readMemory], by simp only [readMemory],
      by simp only [readMemory], by simp only [readMemory], by simp only [readMemory]⟩
      (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
      (by xtx_fact) (by xtx_fact) (by simp only [readMemory]) (by simp only [readMemory])
      small roomy big here (by omega) ?_ ?_ ?_ rfl (kind ▸ rfl) ?_
    · have := field.isLt
      omega
    · simp only [List.length_cons]
      omega
    · intro any fits
      rw [mask_kept (by omega) (by omega), BitVec.add_comm, BitVec.ofNat_add (off + 1),
        BitVec.ofNat_add off, ← BitVec.add_assoc, ← BitVec.add_assoc]
      refine congrArg (fun x : Word => x + BitVec.ofNat 64 $k) ?_
      rw [BitVec.add_assoc d]
      xtx_fact
    · exact read_field $k (kind ▸ by decide) (kind ▸ rfl) at_))

set_option maxRecDepth 65536 in
/-- A length of one byte. -/
theorem leads_nextField1 : NextField 18446744073709551615#64 0x4c := by
  next_field
  match tail with
  | [] =>
    rw [ite_eq_left (by decide)]
    next_short (read_short 1 (kind ▸ rfl) rfl)
  | a :: rest =>
    have fit := pos
    rw [List.length_cons] at fit
    rw [ite_eq_right (by rw [List.length_cons]; omega), kept_mask (by omega) (by omega)]
    have one := text_byte near
    have own : Within S.I (d + (BitVec.ofNat 64 off + 1#64), 1) :=
      near.own.part (.head (by simp))
    have shown : Shown (reads G.p) 1 (d + (BitVec.ofNat 64 off + 1#64), 1) :=
      (near.left (xs := [a])).shown
    xgo_run
    rw [ite_eq_right (by
      change ¬_ = BitVec.ofNat 64 0
      rw [List.length_cons, ofNat_same (by omega) (by omega)]
      omega)]
    xgo_run
    obtain ⟨field, at_, value⟩ := field_one a rest
    rw [low_same a.toNat_lt (by have := a.toNat_lt; omega)]
    next_value 1

set_option maxRecDepth 65536 in
/-- A length of two bytes. -/
theorem leads_nextField2 : NextField 18446744073709551614#64 0x4d := by
  next_field
  match tail with
  | [] =>
    rw [ite_eq_left (by decide)]
    next_short (read_short 2 (kind ▸ rfl) rfl)
  | [a] =>
    rw [ite_eq_left (by rw [List.length_singleton]; decide)]
    next_short (read_short 2 (kind ▸ rfl) rfl)
  | a :: b :: rest =>
    have fit := pos
    rw [List.length_cons, List.length_cons] at fit
    rw [ite_eq_right (by rw [List.length_cons, List.length_cons]; omega),
      kept_mask (by omega) (by omega)]
    have two := text_two near
    have own : Within S.I (d + (BitVec.ofNat 64 off + 1#64), 2) :=
      near.own.part (.head (by simp))
    have shown : Shown (reads G.p) 1 (d + (BitVec.ofNat 64 off + 1#64), 2) :=
      (near.left (xs := [a, b])).shown
    xgo_run
    rw [toNat_small (by omega), ite_eq_right (by omega)]
    xgo_run
    obtain ⟨field, at_, value⟩ := field_two a b rest
    have la := a.toNat_lt
    have lb := b.toNat_lt
    rw [low_same (by omega) (by omega)]
    replace value : field.toNat = a.toNat + 2 ^ 8 * b.toNat := value
    next_value 2

set_option maxRecDepth 65536 in
/-- A length of four bytes. -/
theorem leads_nextField4 : NextField 18446744073709551612#64 0x4e := by
  next_field
  match tail with
  | [] =>
    rw [ite_eq_left (by decide)]
    next_short (read_short 4 (kind ▸ rfl) rfl)
  | [a] =>
    rw [ite_eq_left (by rw [List.length_singleton]; decide)]
    next_short (read_short 4 (kind ▸ rfl) rfl)
  | [a, b] =>
    rw [ite_eq_left (by simp only [List.length_cons, List.length_nil]; decide)]
    next_short (read_short 4 (kind ▸ rfl) rfl)
  | [a, b, c] =>
    rw [ite_eq_left (by simp only [List.length_cons, List.length_nil]; decide)]
    next_short (read_short 4 (kind ▸ rfl) rfl)
  | a :: b :: c :: e :: rest =>
    have fit := pos
    simp only [List.length_cons] at fit
    rw [ite_eq_right (by simp only [List.length_cons]; omega), kept_mask (by omega) (by omega)]
    have four := text_four near
    have own : Within S.I (d + (BitVec.ofNat 64 off + 1#64), 4) :=
      near.own.part (.head (by simp))
    have shown : Shown (reads G.p) 1 (d + (BitVec.ofNat 64 off + 1#64), 4) :=
      (near.left (xs := [a, b, c, e])).shown
    xgo_run
    rw [toNat_small (by omega), ite_eq_right (by omega)]
    xgo_run
    obtain ⟨field, at_, value⟩ := field_four a b c e rest
    have la := a.toNat_lt
    have lb := b.toNat_lt
    have lc := c.toNat_lt
    have le := e.toNat_lt
    rw [low_same (by omega) (by omega)]
    replace value : field.toNat =
      a.toNat + 2 ^ 8 * b.toNat + 2 ^ 16 * c.toNat + 2 ^ 24 * e.toNat := value
    next_value 4

end BtcLean.Impl.ISA.X86.Chain
