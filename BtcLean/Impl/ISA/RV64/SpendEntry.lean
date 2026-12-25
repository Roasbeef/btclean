import BtcLean.Impl.ISA.RV64.SpendTx

/-!
  # The entry of NewEngine in the concrete state on RV64

  Checked claims:
  * The two scripts and the arguments meet the assumptions of NewEngine.
  * The images and the stack area meet the assumptions of OP_CHECKSIG.
  * The arena is empty at the start, so the runtime answers all allocations.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word record)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (base)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime

variable {unlocking locking : List UInt8} {wit : Wit} {t : Word × Array (BitVec 8)}
  {a q x : Word} {n k : Nat}

/-- The stack can be written. -/
theorem writable (lo : 0x10000100 ≤ a.toNat) (fits : a.toNat + n ≤ 2 ^ 64) :
    Span access.writable a n := by
  refine ⟨fits, fun i hi => ?_⟩
  change 0x10000100 ≤ (a + BitVec.ofNat 64 i).toNat
  rw [Pinned.place fits hi]
  omega

/-- The live bytes outside the frame are inputs, and no frame holds inputs. -/
theorem free : StackClear Live old := by
  intro a n span gap
  have each : Span Input a n := by
    refine ⟨span.1, fun i hi => (span.2 i hi).resolve_right fun inner => ?_⟩
    have := gap i hi
    have := (a + BitVec.ofNat 64 i).isLt
    simp only [old, BitVec.toNat_sub, BitVec.reduceAdd, BitVec.reduceToNat] at *
    omega
  exact ⟨gap, off_frame each (by decide) (by decide), off_frame each (by decide) (by decide)⟩

/-- The width of each opcode can be read. -/
theorem width_access (op : UInt8) {off k : Nat} (fits : off + k ≤ 32) (even : off % k = 0)
    (small : 32 % k = 0) :
    DataAccess access.readable (record btcdRV64OpcodesBase op + BitVec.ofNat 64 off) k := by
  have lt := op.toNat_lt
  have at_ : (record btcdRV64OpcodesBase op + BitVec.ofNat 64 off).toNat =
      0xa74aa0 + op.toNat * 32 + off := by
    simp only [record, btcdRV64OpcodesBase, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, UInt8.toNat_toBitVec, BitVec.reduceToNat,
      BitVec.toNat_ofNat]
    omega
  refine ⟨?_, readable (by omega)⟩
  rw [at_]
  have base : 0xa74aa0 % k = 0 := by
    have : 0xa74aa0 = 32 * 342613 := by decide
    rw [this, Nat.mul_mod, small, Nat.zero_mul, Nat.zero_mod]
  rw [Nat.add_mod, Nat.add_mod (0xa74aa0), base, Nat.mul_mod, small, even]
  simp

/-- The memory reads of the tokenizer. -/
theorem lookup {bytes : List UInt8} (fits : a.toNat + bytes.length ≤ 2 ^ 64) (op : UInt8) :
    Next.LookupAccess access a bytes.length op :=
  ⟨⟨by decide, readable (by decide)⟩, ⟨by decide, readable (by decide)⟩, readable fits,
    width_access op (off := 24) (k := 8) (by decide) (by decide) (by decide)⟩

section

variable (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)

include one two

/-- A script among the inputs meets the assumptions of the parser. The runtime
protects the inputs. -/
theorem parse_own {bytes : List UInt8} (span : Span Input a bytes.length)
    (contents : ∀ i (hi : i < bytes.length),
      mem unlocking locking wit (a + word i) = bytes[i].toBitVec)
    (short : bytes.length ≤ 10000) (valid : Spend.Parses bytes) :
    ParseInput access Input (mem unlocking locking wit) old thread a (word bytes.length)
      bytes where
  access := {
    layout := {
      parser := (code_linked (wit := wit) one two
        (t := (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses)) (by pick_image)).1
      separate := off_frame (Low.input (by decide +kernel)) (by decide) (by decide)
      read := readable (by decide)
      write := writable (by decide) (by decide)
      aligned := by decide
      next := (code_linked (wit := wit) one two (t := (btcdRV64NextBase, btcdRV64Next))
        (by pick_image)).1
      away := off_frame (Low.input (by decide +kernel)) (by decide) (by decide)
      spill := ⟨by decide, writable (by decide) (by decide)⟩
      reload := ⟨by decide, readable (by decide)⟩ }
    guard := ⟨by decide, readable (by decide)⟩
    guardFrame := off_frame (high_input (by decide) (by decide)) (by decide) (by decide)
    guardSpill := off_frame (high_input (by decide) (by decide)) (by decide) (by decide)
    tables := ⟨off_frame span (by decide) (by decide),
      off_frame (Low.input (by decide)) (by decide) (by decide),
      off_frame (Low.input (by decide)) (by decide) (by decide),
      off_frame (Low.input (by decide)) (by decide) (by decide)⟩
    spill := ⟨off_frame span (by decide) (by decide),
      off_frame (Low.input (by decide)) (by decide) (by decide),
      off_frame (Low.input (by decide)) (by decide) (by decide),
      off_frame (Low.input (by decide)) (by decide) (by decide)⟩
    separate := off_frame (Low.input (by decide +kernel)) (by decide) (by decide)
    barrier := ⟨by decide, readable (by decide)⟩
    flag := off_frame (Low.input (by decide)) (by decide) (by decide)
    flagSpill := off_frame (Low.input (by decide)) (by decide) (by decide)
    lookup := fun _ _ => lookup span.1 _ }
  outside := ⟨off_frame span (by decide) (by decide),
    off_frame (Low.input (by decide)) (by decide) (by decide),
    off_frame (Low.input (by decide)) (by decide) (by decide),
    off_frame (Low.input (by decide)) (by decide) (by decide)⟩
  backing := span
  contents := contents
  fits := by rw [word, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (by omega)).ge
  limit := by rw [word, BitVec.toNat_ofNat]; omega
  valid := valid

/-- The same for the constructor, where the runtime protects more. -/
theorem parse_input {bytes : List UInt8} (span : Span Input a bytes.length)
    (contents : ∀ i (hi : i < bytes.length),
      mem unlocking locking wit (a + word i) = bytes[i].toBitVec)
    (short : bytes.length ≤ 10000) (valid : Spend.Parses bytes) :
    ParseInput access Live (mem unlocking locking wit) old thread a (word bytes.length) bytes :=
  (parse_own one two span contents short valid).rebase (fun _ _ => rfl) fun _ => .inl

/-- The scripts are inputs. -/
theorem script_spans :
    Span Input 0x40010000 unlocking.length ∧ Span Input 0x40020000 locking.length :=
  ⟨high_input (by decide) (by change 0x40010000 + _ ≤ 0x50000000; omega),
    high_input (by decide) (by change 0x40020000 + _ ≤ 0x50000000; omega)⟩

omit one two in
private theorem field {v : Word} (at_ : 0x30000000 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x50000000)
    (even : a.toNat % 8 = 0) (eq : readLE (mem unlocking locking wit) a 8 = v) :
    Spend.Field (DataAccess access.readable) (mem unlocking locking wit) old a v :=
  ⟨⟨even, readable (by omega)⟩, off_frame (high_input at_.1 at_.2) (by decide) (by decide), eq⟩

/-- The arguments of NewEngine. -/
def arguments : Spend.Entry (DataAccess access.readable) (mem unlocking locking wit) old tx 0 0 1
    unlocking.length where
  slots := 0x40000100
  input := 0x40000200
  script := 0x40010000
  cap := word unlocking.length
  valid := by decide
  fits := by decide
  index := rfl
  size := field (by decide) (by decide) (header one two (i := 2) (by decide))
  data := field (by decide) (by decide) (header one two (i := 1) (by decide))
  slot := field (by decide) (by decide) (by
    have := entry_in (wit := wit) one two
    have slots : readLE (mem unlocking locking wit) (tx + 8) 8 = 0x40000100 :=
      header one two (i := 1) (by decide)
    rw [Spend.TxRead.entry, slots] at this
    exact this)
  ptr := field (by decide) (by decide) (input_word (wit := wit) one two (i := 5) (by decide))
  length := field (by decide) (by decide) (input_word (wit := wit) one two (i := 6) (by decide))
  capacity := field (by decide) (by decide) (input_word (wit := wit) one two (i := 7) (by decide))

/-- The constructor reads the number of witness items. -/
theorem witness_fields : (arguments (wit := wit) one two).WitnessFields Live wit.count := by
  have at_ {b : Word} (lo : 0x30000000 ≤ b.toNat) (hi : b.toNat + 8 ≤ 0x50000000) :
      Span Live b 8 := (high_input lo hi).mono fun _ => .inl
  exact {
    length := (⟨⟨by decide, readable (by decide)⟩,
      off_frame (high_input (by decide) (by decide)) (by decide) (by decide),
      input_word one two (i := 9) (by decide)⟩ : Spend.Field (DataAccess access.readable)
        (mem unlocking locking wit) old (0x40000200 + 72) (word wit.count))
    fits := by have := wit.count.isLt; omega
    sizeLive := at_ (by decide) (by decide)
    dataLive := at_ (by decide) (by decide)
    slotLive := at_ (b := 0x40000100) (by decide) (by decide)
    lengthLive := at_ (b := 0x40000200 + 72) (by decide) (by decide) }

/-- The arena is empty, and nothing in use belongs to it. -/
theorem started : Stage Live 0x800000 (mem unlocking locking wit) := by
  have same : ∀ x, arena.strict.records x →
      mem unlocking locking wit x = arena.settle (fun _ => 0) 0 x := by
    intro x mine
    refine Pinned.lookup_other (List.any_eq_false.mpr fun t at_ hit => ?_)
    have span := piece_input one two at_
    have hit := of_decide_eq_true hit
    have := span.2 (x.toNat - t.1.toNat) (by omega)
    rw [show t.1 + BitVec.ofNat 64 (x.toNat - t.1.toNat) = x from BitVec.eq_of_toNat_eq (by
      rw [Pinned.place (n := t.2.size) span.1 (by omega)]; omega)] at this
    exact this.user mine
  obtain ⟨live, room⟩ := arena.strict.view _ _ same
  refine ⟨fun x l => ?_, fun x l => ?_, ?_⟩
  · change x.toNat < 0x10000100 + _ ∨ 0x10000100 + 8 * 0x100000 ≤ x.toNat
    rcases l with (⟨low, -⟩ | high) | frame
    · exact .inl (by omega)
    · exact .inr (by omega)
    · refine .inr ?_
      have := x.isLt
      simp only [old, BitVec.toNat_sub, BitVec.reduceAdd, BitVec.reduceToNat] at frame
      omega
  · rcases l with input | frame
    · exact input.user
    · intro mine
      have := record_cells mine
      have := x.isLt
      simp only [old, BitVec.toNat_sub, BitVec.reduceAdd, BitVec.reduceToNat] at frame
      omega
  · rw [room, GoBump.strict_room (GoBump.valid_settle (Nat.zero_le _) fun _ _ => rfl)]
    change _ ≤ 8 * (0x100000 - min 0x100000 (readLE _ _ 8).toNat)
    rw [(arena.settle_read _ 0).1]
    decide

end

end BtcLean.Impl.ISA.RV64.Example
