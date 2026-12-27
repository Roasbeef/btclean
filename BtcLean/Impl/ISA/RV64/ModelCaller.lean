import BtcLean.Impl.ISA.RV64.EngineParseInvalid
import BtcLean.Impl.ISA.RV64.ModelArrival
import BtcLean.Impl.ISA.RV64.ModelPush

/-!
  # The arguments of NewEngine in the example on RV64

  Checked claims:
  * The example memory holds both scripts and the record of the selected input for NewEngine
    and its tokenizer.
  * The frames of NewEngine and of its callees miss all of these bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Spend.TxFixture (Slice)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word OutsideTables)

set_option maxRecDepth 65536

variable {c : Scene} {flags : Script.Flags} {amount link purse object cache a b v : Word}
  {n k : Nat} {t : Word × Array (BitVec 8)} {bytes : List UInt8} {P : Word → Prop} {m : Memory}

/-- The registers of NewEngine's caller. The caller gives the output script, the transaction,
the index of the input, the flags, the pointer `cache` to the hashes and the amount. It gives
the signature cache of the scene, or nil. The method table and the object of the source of
other outputs are `purse` and `object`. -/
def handing (cache : Word) (c : Scene) (flags : Script.Flags) (amount link purse object : Word)
    (j : Nat) : Word :=
  if j = 1 then link else if j = 2 then root + 200 else if j = 8 then amount
  else if j = 10 then 0x9000 else if j = 11 ∨ j = 12 then word c.pk.length
  else if j = 13 then 0x2000 else if j = 14 then word c.index
  else if j = 15 then (Spend.btcdFlagWord flags).zeroExtend 64
  else if j = 16 then c.signer else if j = 17 then cache else if j = 27 then thread
  else if j = 9 then purse else if j = 18 then object else 0

/-- The registers of a caller that passes the cached hashes. -/
abbrev passing (c : Scene) (flags : Script.Flags) (amount link purse object : Word) : Nat → Word :=
  handing Scene.cache c flags amount link purse object

/-- The registers of a caller that gives no source of other outputs. -/
abbrev asking (c : Scene) (flags : Script.Flags) (amount link : Word) : Nat → Word :=
  passing c flags amount link 0 0

/-- A range below the arena is one that the caller relies on. -/
theorem Low.live (low : Low a n) : Span live a n := low.held.mono fun _ => given_live

/-- It misses all frames. -/
theorem Low.apart (low : Low a n) (high : 0x4000000 ≤ b.toNat) (fits : b.toNat + k ≤ 2 ^ 64) :
    DisjointRead b k a n := by
  unfold Low at low
  intro j lt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- It can be read. -/
theorem Low.read (low : Low a n) (lined : a.toNat % n = 0) : DataAccess permissions.readable a n :=
  ⟨lined, low.held.mono fun _ => given_readable⟩

/-- A range that the caller gives and that all frames miss. -/
def Aside (a : Word) (n : Nat) : Prop :=
  Span given a n ∧ ∀ (b : Word) (k : Nat), 0x4000000 ≤ b.toNat → b.toNat + k ≤ 0xe0000000000000 →
    DisjointRead b k a n

/-- A range below the arena is one of these. -/
theorem Low.aside (low : Low a n) : Aside a n :=
  ⟨low.held, fun _ _ high fits => low.apart high (by omega)⟩

/-- So it can stand for one. -/
instance : Coe (Low a n) (Aside a n) := ⟨Low.aside⟩

/-- The caller relies on the stack bound of the goroutine. -/
theorem guard_live : Span live (thread + 16) 8 := guard_held.mono fun _ => given_live

/-- The stack bound can be read. -/
theorem guard_read : DataAccess permissions.readable (thread + 16) 8 :=
  ⟨by decide, guard_held.mono fun _ => given_readable⟩

/-- It lies below the stack. -/
theorem guard_apart (high : 0x80000000000000 ≤ b.toNat) (fits : b.toNat + k ≤ 2 ^ 64) :
    DisjointRead b k (thread + 16) 8 := by
  intro j lt
  rw [BitVec.toNat_sub, BitVec.toNat_add, thread_at, BitVec.toNat_ofNat]
  omega

/-- Linked code, as the theorems on NewEngine state it. -/
theorem coded (h : Based m) (mem : t ∈ code) :
    Loaded live root m t.1 t.2 (TextAccess permissions t.1 t.2.size) :=
  have low := symbol_low (List.mem_append_left data mem)
  ⟨(linked h mem).2.2, (linked h mem).1, low.live, low.apart (by decide) (by decide)⟩

/-- Linked constants, as the theorems on NewEngine state them. -/
theorem described (h : Based m) (mem : t ∈ data) :
    Loaded live root m t.1 t.2 (Span permissions.readable t.1 t.2.size) :=
  have low := symbol_low (List.mem_append_right code mem)
  ⟨(constant h mem).2.2, (constant h mem).1, low.live, low.apart (by decide) (by decide)⟩

/-- A range of the stack. -/
theorem stacked (all : ∀ x : Word, 0x4000000 ≤ x.toNat → P x) (low : 0x4000000 ≤ a.toNat)
    (high : a.toNat + n ≤ 2 ^ 64) : Span P a n :=
  interval high fun x lo _ => all x (by omega)

/-- The record of an opcode lies in the table. -/
theorem opcode_low (op : UInt8) (j : Nat) (few : n + j ≤ 32) :
    Low (Tokenizer.record btcdRV64OpcodesBase op + word j) n ∧
      (Tokenizer.record btcdRV64OpcodesBase op + word j).toNat % 8 = j % 8 := by
  have small := op.toBitVec.isLt
  have base : btcdRV64OpcodesBase.toNat % 8 = 0 ∧ 0xa61fd8 ≤ btcdRV64OpcodesBase.toNat ∧
    btcdRV64OpcodesBase.toNat + 256 * 32 ≤ 0xfe0000 := by decide
  have pos : (Tokenizer.record btcdRV64OpcodesBase op + word j).toNat =
      btcdRV64OpcodesBase.toNat + op.toBitVec.toNat * 32 + j := by
    simp only [Tokenizer.record, word, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.reduceToNat, BitVec.toNat_ofNat]
    omega
  unfold Low
  rw [pos]
  omega

/-- The tokenizer can read a script that the caller gives, and all frames miss it. -/
theorem readable_at (aside : Aside a bytes.length) :
    Parse.Readable permissions (child root) thread a bytes ∧
      OutsideTables root 296 a bytes.length btcdRV64Slot btcdRV64OpcodesBase
        btcdRV64SuccessBase := by
  have tables {b : Word} {k : Nat} (high : 0x4000000 ≤ b.toNat)
      (fits : b.toNat + k ≤ 0xe0000000000000) :
      OutsideTables b k a bytes.length btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase :=
    have wide : b.toNat + k ≤ 2 ^ 64 := by omega
    ⟨aside.2 b k high fits, Low.apart (by unfold Low; decide) high wide,
      Low.apart (by unfold Low; decide) high wide, Low.apart (by unfold Low; decide) high wide⟩
  have parser : (btcdRV64CheckScriptParsesBase, btcdRV64CheckScriptParses) ∈ code := by
    simp [code]
  have next : (btcdRV64NextBase, btcdRV64Next) ∈ code := by simp [code]
  have run {t : Word × Array (BitVec 8)} (mem : t ∈ code) :
      TextAccess permissions t.1 t.2.size := by
    obtain ⟨even, -, low⟩ := code_low t mem
    refine ⟨even, interval (by omega) fun x lo hi => ?_⟩
    change x.toNat < 0x400000
    omega
  refine ⟨{
    layout := {
      parser := run parser
      separate := (symbol_low (List.mem_append_left data parser)).apart (by decide) (by decide)
      read := stacked (fun _ => readable_high) (by decide) (by decide)
      write := stacked (fun _ h => h) (by decide) (by decide)
      aligned := by decide
      next := run next
      away := (symbol_low (List.mem_append_left data next)).apart (by decide) (by decide)
      spill := ⟨by decide, stacked (fun _ h => h) (by decide) (by decide)⟩
      reload := ⟨by decide, stacked (fun _ => readable_high) (by decide) (by decide)⟩ }
    guard := guard_read
    guardFrame := guard_apart (by decide) (by decide)
    guardSpill := guard_apart (by decide) (by decide)
    tables := tables (by decide) (by decide)
    spill := tables (by decide) (by decide)
    separate := (symbol_low (List.mem_append_left data next)).apart (by decide) (by decide)
    barrier := Low.read (by unfold Low; decide) (by decide)
    flag := Low.apart (by unfold Low; decide) (by decide) (by decide)
    flagSpill := Low.apart (by unfold Low; decide) (by decide) (by decide)
    lookup := fun j lt => ⟨Low.read (by unfold Low; decide) (by decide),
      Low.read (by unfold Low; decide) (by decide), aside.1.mono fun _ => given_readable,
      (opcode_low (n := 8) bytes[j] 24 (by decide)).1.read (opcode_low (n := 8) _ 24 le_rfl).2⟩ },
    tables (by decide) (by decide)⟩

/-- The two scripts are in the memory. -/
theorem script_low (l : c.Fits) : Low 0xc000 c.sig.length ∧ Low 0x9000 c.pk.length := by
  have one := l.sig
  have two := l.pk
  constructor
  · refine .inl ⟨by decide, ?_⟩
    change 0xc000 + _ ≤ _
    omega
  · refine .inl ⟨by decide, ?_⟩
    change 0x9000 + _ ≤ _
    omega

/-- Their bytes. -/
theorem script_text (l : c.Fits) :
    (∀ j (lt : j < c.sig.length), c.start (0xc000 + word j) = c.sig[j].toBitVec) ∧
      ∀ j (lt : j < c.pk.length), c.start (0x9000 + word j) = c.pk[j].toBitVec := by
  have one := l.sig
  have two := l.pk
  have move (b : Nat) (j : Nat) (high : 0x9000 ≤ b) (low : b + j < 0xf000) :
      c.start (word b + word j) = Spend.TxFixture.memory c.body c.index c.input c.sig c.pk
        segments (word b + word j) := by
    have at_ : (word b + word j).toNat = b + j := by
      rw [BitVec.toNat_add, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [start_plain l (by omega) (by unfold Slice; omega), Scene.plain, ite_eq_left (by omega)]
  exact ⟨fun j lt => (move 0xc000 j (by decide) (by omega)).trans
      (Spend.SplitFixture.unlockingWith (loader l).front j lt),
    fun j lt => (move 0x9000 j (by decide) (by omega)).trans
      (Spend.SplitFixture.lockingWith (loader l).front j lt)⟩

/-- A script of the example is an input of the parser. -/
theorem parse_input {most : Nat} (aside : Aside a bytes.length) (small : bytes.length ≤ most)
    (contents : ∀ j (lt : j < bytes.length), m (a + word j) = bytes[j].toBitVec)
    (parses : Spend.Parses bytes) (bound : most ≤ 2 ^ 30 := by decide) :
    ParseInput permissions live m root thread a (word bytes.length) bytes := by
  have size : (word bytes.length).toNat = bytes.length := by
    rw [word, BitVec.toNat_ofNat]
    omega
  obtain ⟨access, outside⟩ := readable_at aside
  exact ⟨access, outside, aside.1.mono fun _ => given_live, contents, size.ge, by omega, parses⟩

/-- So is a script that ends inside a push. -/
theorem invalid_input {most : Nat} (aside : Aside a bytes.length) (small : bytes.length ≤ most)
    (contents : ∀ j (lt : j < bytes.length), m (a + word j) = bytes[j].toBitVec)
    (invalid : ¬Spend.Parses bytes) (bound : most ≤ 2 ^ 30 := by decide) :
    InvalidInput permissions live m root thread a (word bytes.length) bytes := by
  have size : (word bytes.length).toNat = bytes.length := by
    rw [word, BitVec.toNat_ofNat]
    omega
  obtain ⟨access, outside⟩ := readable_at aside
  exact ⟨access, outside, aside.1.mono fun _ => given_live, contents, size.ge, by omega, invalid⟩

/-- A word below the arena is a field of the caller. -/
private theorem field (low : Low a 8) (lined : a.toNat % 8 = 0) (eq : readLE c.start a 8 = v) :
    Spend.Field (DataAccess permissions.readable) c.start root a v :=
  ⟨low.read lined, low.apart (by decide) (by decide), eq⟩

/-- A word of the transaction. -/
private theorem kept_word (l : c.Fits) (low : a.toNat + 8 ≤ 0x4000000)
    (away : a.toNat + 8 ≤ 0x4040 ∨ 0x4058 ≤ a.toNat) :
    readLE c.start a 8 = readLE c.plain a 8 :=
  Spend.TxRead.Spans.keep (P := fun x => x.toNat < 0x4000000 ∧ ¬Slice x.toNat)
    (fun x h => start_plain l (by omega) h.2)
    (interval (by omega) fun x lo hi => ⟨by omega, by unfold Slice; omega⟩)

/-- The address of the pointer to the selected input. -/
private theorem slot_at (few : k ≤ 2 ^ 21) :
    (0x1000000 : Word) + (word k <<< 3) = 0x1000000 + word (8 * k) ∧
      ((0x1000000 : Word) + word (8 * k)).toNat = 0x1000000 + 8 * k := by
  refine ⟨congrArg _ (BitVec.eq_of_toNat_eq ?_), ?_⟩
  · simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    change (0x1000000 + _) % _ = _
    omega

/-- The record of the selected input. -/
private theorem record (l : c.Fits) :
    readLE c.start (0x1000000 + word (8 * c.index)) 8 = 0x4000 ∧
      readLE c.start 0x4028 8 = 0xc000 ∧ readLE c.start 0x4030 8 = word c.sig.length ∧
        readLE c.start 0x4038 8 = word c.sig.length := by
  have seen := (loader l).complete
  have valid := seen.valid
  have few := l.bounds.inputs
  obtain ⟨slot, ⟨-, -, script, -⟩, -⟩ := seen.input c.index valid
  have same : c.body.inputs.val[c.index].scriptSig.code.val = c.sig := by
    have := (List.getElem?_eq_getElem valid).symm.trans l.selected
    rw [Option.some.inj this]
    rfl
  rw [Spend.TxFixture.inputPtr, ite_eq_left rfl] at slot script
  rw [Spend.TxFixture.inputScript, ite_eq_left rfl, same] at script
  have at_ := (slot_at (k := c.index) (by omega)).2
  exact ⟨(kept_word l (by omega) (by omega)).trans slot,
    (kept_word l (by decide) (by decide)).trans script.1,
    (kept_word l (by decide) (by decide)).trans script.2.1,
    (kept_word l (by decide) (by decide)).trans script.2.2⟩

/-- The arguments of NewEngine lead to the selected input. -/
def entry (l : c.Fits) (flags : Script.Flags) (amount link : Word)
    {purse object cache : Word} :
    Spend.Entry (DataAccess permissions.readable) c.start root
      (handing cache c flags amount link purse object 13)
      (handing cache c flags amount link purse object 14) c.index c.body.inputs.val.length
      c.sig.length where
  slots := 0x1000000
  input := 0x4000
  script := 0xc000
  cap := word c.sig.length
  valid := (loader l).complete.valid
  fits := l.bounds.inputs.trans_lt (by decide)
  index := rfl
  size := field (a := 0x2010) (.inl (by decide)) (by decide)
    ((kept_word l (by decide) (by decide)).trans (loader l).complete.ins.2.1)
  data := field (a := 0x2008) (.inl (by decide)) (by decide)
    ((kept_word l (by decide) (by decide)).trans (loader l).complete.ins.1)
  slot := by
    obtain ⟨eq, at_⟩ := slot_at (k := c.index)
      ((loader l).complete.valid.le.trans (l.bounds.inputs.trans (by decide)))
    have few := (loader l).complete.valid.le.trans l.bounds.inputs
    change Spend.Field _ _ _ ((0x1000000 : Word) + (word c.index <<< 3)) _
    rw [eq]
    exact field (by unfold Low; omega) (by omega) (record l).1
  ptr := field (a := 0x4028) (.inl (by decide)) (by decide) (record l).2.1
  length := field (a := 0x4030) (.inl (by decide)) (by decide) (record l).2.2.1
  capacity := field (a := 0x4038) (.inl (by decide)) (by decide) (record l).2.2.2

/-- The record of the input also leads to its witness. -/
theorem entry_witness (l : c.Fits) :
    (entry l flags amount link (purse := purse) (object := object)
      (cache := cache)).WitnessFields live c.items.length where
  length := field (a := 0x4048) (.inl (by decide)) (by decide) (slice_at l).2.1
  fits := l.items.trans_lt (by decide)
  sizeLive := Low.live (a := 0x2010) (.inl (by decide))
  dataLive := Low.live (a := 0x2008) (.inl (by decide))
  slotLive := by
    obtain ⟨eq, at_⟩ := slot_at (k := c.index)
      ((loader l).complete.valid.le.trans (l.bounds.inputs.trans (by decide)))
    have few := (loader l).complete.valid.le.trans l.bounds.inputs
    change Span _ ((0x1000000 : Word) + (word c.index <<< 3)) _
    rw [eq]
    exact Low.live (by unfold Low; omega)
  lengthLive := Low.live (a := 0x4048) (.inl (by decide))

end BtcLean.Impl.ISA.RV64.Model
