import BtcLean.Impl.ISA.RV64.Chain.BtcdNextData
import BtcLean.Impl.ISA.RV64.Chain.Go.FieldWord
import BtcLean.Impl.ISA.RV64.Chain.Go.TextByte

/-!
  # btcd's script tokenizer on RV64: pushes with a length field

  Checked claims:
  * `leads_nextField1`, `leads_nextField2`, `leads_nextField4`: the function reads the length in
    one, two or four bytes, and the tokenizer moves behind the data, or the script is too short.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go BlockRules
open Wide

/-- A push for an opcode `op` with a length field and this width in btcd's table. -/
def NextField (width : Word) (kind : UInt8) : Prop :=
  ∀ {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {d : Word} {cap off : Nat}
    {script tail : List UInt8} {op : UInt8}, op = kind →
    Runtime G → TokenLibrary G → OpcodeRecords G S → Linked G.p BtcdJumpsRV64.image m →
    Linked G.p BtcdSigOpsRV64.image m → NextState G S u start d cap script.length off m →
    r 2 = u 2 + 18446744073709551512#64 → r 27 = G.thread → r 5 = opcodeRecord op →
    r 6 = BitVec.ofNat 64 off → r 7 = BitVec.ofNat 64 script.length → r 9 = BitVec.ofNat 64 off →
    r 10 = u 10 → r 18 = d → r 19 = width → Text G S d script → script.length < 2 ^ 31 →
    script.length ≤ cap → cap < 2 ^ 63 → script.drop off = op :: tail →
    Leads G.p G.lib ⟨0x2d8aee#64, r, m⟩ (Returned G ⟨btcdRV64TokenNextBase, u, start⟩
      [(u 2 + 8#64, 8), (u 10, 88)] (2 * G.fee) (NextOut G start (u 10) d cap off script))

set_option hygiene false in
/-- The code in front of the length field. -/
local macro "next_field" : tactic => `(tactic| (
    intro G S u r start m d cap off script tail op kind rt lib table jumps code state top
      thread' at5 at6
      at7 at9 at10 at18 at19 text small roomy big here
    have barrier := rt.flag
    have fail := @leads_nextFail3
    have data := @leads_nextData
    have pos : (script.drop off).length = tail.length + 1 := by rw [here]; rfl
    rw [List.length_drop] at pos
    have near := text.drop (n := off) (by omega)
    rw [here] at near
    replace near := near.behind
    rw [BitVec.add_assoc] at near
    obtain ⟨now, frame, spill, cells, away, far, back, link, thread, ptr, len, space, off', err⟩ :=
      state
    have still := now.world.still
    have skirts := now.skirts
    have behind : BitVec.ofNat 64 script.length - BitVec.ofNat 64 off +
        18446744073709551615#64 = BitVec.ofNat 64 tail.length := by
      rw [gap_ge (by omega), pos]
      bv_omega
    have room : BitVec.ofNat 64 cap - BitVec.ofNat 64 off + 18446744073709551615#64 =
        BitVec.ofNat 64 (cap - off - 1) := by
      rw [gap_ge (by omega)]
      bv_omega
    have stored : NextState G S u start d cap script.length off
        (Btcd.RiscV.storeLE 8 m (u 2 + 8#64) (u 10)) := by
      refine ⟨now.stores (by region), frame, spill, cells, away, far, by simp only [readMemory],
        link, thread, ?_, ?_, ?_, ?_, ?_⟩
      iterate 5 simp only [readMemory]
    go_run
    rw [behind, room, toInt_small (by omega), gap_ge (i := script.length) (k := off) (by omega),
      gap_ge (i := cap) (k := off) (by omega), pos]))

set_option hygiene false in
/-- The script is too short for the length field, by the last argument. -/
local macro "next_short " none:term:max : tactic => `(tactic| (
    refine fail (op := op) rt lib table jumps code stored (by tx_fact) (by tx_fact) (by tx_fact)
      (by simp only [readMemory]) (by rw [here]; simp) fun op' tail' at' => ?_
    obtain ⟨rfl, rfl⟩ := List.cons.inj (here.symm.trans at')
    exact $none))

set_option hygiene false in
/-- The field has `k` bytes and has been read. The data comes next. -/
local macro "next_value " k:num width:term:max : tactic => `(tactic| (
    rw [toNat_small (by simp only [List.length_cons]; omega),
      ite_eq_right (by simp only [List.length_cons]; omega), ← value]
    refine data (op := op) (k := $k) (width := $width) (n := field.toNat) (body := rest) rt
      lib table jumps code
      stored (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
      (by tx_fact) (by tx_fact) (by decide) (by tx_fact)
      (by tx_fact) (by tx_fact) (by simp only [readMemory]) small roomy big here (by omega) ?_ ?_
      ?_ rfl (kind ▸ rfl) ?_
    · have := field.isLt
      omega
    · simp only [List.length_cons]
      omega
    · intro any fits
      rw [cut_after (by omega) (by omega), BitVec.ofNat_add (off + 1), ← BitVec.add_assoc]
      refine congrArg (· + BitVec.ofNat 64 $k) ?_
      exact Eq.trans (b := p) (by tx_fact) (by rw [← spot, BitVec.ofNat_add])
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
    rw [List.length_cons] at pos
    rw [ite_eq_right (by rw [List.length_cons]; omega),
      cut_after (by omega) (by omega), BitVec.add_comm _ d]
    generalize spot : d + (BitVec.ofNat 64 off + 1#64) = p at near ⊢
    have one := near.byte
    have own : Within S.I (p, 1) := near.own.part (.head (by simp))
    have shown : Shown G.p.readable 1 (p, 1) := (near.left (xs := [a])).shown
    go_run
    rw [ite_eq_right (by
      change ¬_ = BitVec.ofNat 64 0
      rw [List.length_cons, ofNat_same (by omega) (by omega)]
      omega)]
    go_run
    obtain ⟨field, at_, value⟩ := field_one a rest
    next_value 1 18446744073709551615#64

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
    rw [ite_eq_right (by rw [List.length_cons, List.length_cons]; omega),
      cut_after (by rw [List.length_cons, List.length_cons] at pos; omega) (by omega),
      BitVec.add_comm _ d]
    generalize spot : d + (BitVec.ofNat 64 off + 1#64) = p at near ⊢
    have one := near.byte
    have two := near.behind.byte
    have own : Within S.I (p, 2) := near.own.part (.head (by simp))
    have shown : Shown G.p.readable 1 (p, 2) := (near.left (xs := [a, b])).shown
    rw [List.length_cons, List.length_cons] at pos
    go_run
    rw [toNat_small (by omega), ite_eq_right (by omega)]
    go_run
    obtain ⟨field, at_, value⟩ := field_two a b rest
    have la := a.toNat_lt
    have lb := b.toNat_lt
    rw [join_byte (by omega) (by omega), low_sixteen (by omega)]
    replace value : field.toNat = a.toNat + 2 ^ 8 * b.toNat := value
    next_value 2 18446744073709551614#64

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
    simp only [List.length_cons] at pos
    rw [ite_eq_right (by simp only [List.length_cons]; omega), cut_after (by omega) (by omega),
      BitVec.add_comm _ d]
    generalize spot : d + (BitVec.ofNat 64 off + 1#64) = p at near ⊢
    have one := near.byte
    have two := near.behind.byte
    have three := near.behind.behind.byte
    have four := near.behind.behind.behind.byte
    rw [BitVec.add_assoc] at three
    rw [BitVec.add_assoc, BitVec.add_assoc] at four
    have own : Within S.I (p, 4) := near.own.part (.head (by simp))
    have shown : Shown G.p.readable 1 (p, 4) := (near.left (xs := [a, b, c, e])).shown
    go_run
    rw [toNat_small (by omega), ite_eq_right (by omega)]
    go_run
    obtain ⟨field, at_, value⟩ := field_four a b c e rest
    have la := a.toNat_lt
    have lb := b.toNat_lt
    have lc := c.toNat_lt
    have le := e.toNat_lt
    rw [join_over (by omega) (by omega), join_over (by omega) (by omega),
      join_over (by omega) (by omega)]
    replace value : field.toNat =
      a.toNat + 2 ^ 8 * b.toNat + 2 ^ 16 * c.toNat + 2 ^ 24 * e.toNat := value
    next_value 4 18446744073709551612#64

end BtcLean.Impl.ISA.RV64.Chain
