import BtcLean.Impl.ISA.X86.EngineScriptInput
import BtcLean.Impl.ISA.X86.ExecuteKeyCaller
import BtcLean.Impl.ISA.X86.ModelObjects

/-!
  # The caller of the engine in the example memory

  Checked claims:
  * NewEngine can read both scripts of the example, also if a push is incomplete.
  * The example memory meets all assumptions about the caller of NewEngine for
    every transaction, every key script and every flag combination in range.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Spend (TxRecord.ScriptAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word OutsideTables)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine

variable {body : TxBody} {i : Nat} {input : TxIn} {sig pk : List UInt8} {flags : Script.Flags}
  {a b : Word} {n k : Nat} {t : Word × Array (BitVec 8)} {f : Flags}

/-- The registers of the caller. -/
def registers (flags : Script.Flags) (i : Nat) (pk : List UInt8) (j : Nat) : Word :=
  if j = 0 then 0x9000 else if j = 1 ∨ j = 3 then word pk.length
  else if j = 4 then old + 200 else if j = 6 then word i else if j = 7 then 0x2000
  else if j = 8 then (Spend.btcdFlagWord flags).zeroExtend 64
  else if j = 14 then thread else 0

/-- Linked code, as the engine's theorems state it. -/
theorem coded (l : Fits body i input sig pk) (mem : t ∈ code) :
    Loaded live old (start body i input sig pk) t.1 t.2
      (UserSpan permissions.executable t.1 t.2.size) :=
  have low := symbol_low (List.mem_append_left data mem)
  ⟨(linked l mem).2.2, (linked l mem).1, low.live, low.apart (by decide) (by decide)⟩

/-- Linked constants, as the engine's theorems state them. -/
theorem described (l : Fits body i input sig pk) (mem : t ∈ data) :
    Loaded live old (start body i input sig pk) t.1 t.2
      (UserSpan permissions.readable t.1 t.2.size) :=
  have low := symbol_low (List.mem_append_right code mem)
  ⟨loaded l (symbol_mem (List.mem_append_right _ mem)), low.read, low.live,
    low.apart (by decide) (by decide)⟩

private theorem stack {P : Word → Prop} (all : ∀ x : Word, 0x4000000 ≤ x.toNat →
    x.toNat < 2 ^ 47 → P x) (low : 0x4000000 ≤ a.toNat) (high : a.toNat + n ≤ 2 ^ 47) :
    UserSpan P a n :=
  interval (by omega) fun x lo hi => ⟨by omega, all x (by omega) (by omega)⟩

private theorem opcode_low (op : UInt8) :
    Low (Tokenizer.record btcdAMD64OpcodesBase op + 24) 8 := by
  have small := op.toBitVec.isLt
  have pos : (Tokenizer.record btcdAMD64OpcodesBase op + 24).toNat =
      btcdAMD64OpcodesBase.toNat + op.toBitVec.toNat * 32 + 24 := by
    have base : btcdAMD64OpcodesBase.toNat < 2 ^ 32 := by decide
    simp only [Tokenizer.record, BitVec.toNat_add, BitVec.toNat_mul, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.reduceToNat]
    omega
  have below : 0xf9c028 ≤ btcdAMD64OpcodesBase.toNat ∧
    btcdAMD64OpcodesBase.toNat + 256 * 32 ≤ 0xfe0000 := by decide
  unfold Low
  rw [pos]
  omega

/-- NewEngine can read a script in readable memory outside its stack area. The last push can be
incomplete. -/
theorem script_anywhere (l : Fits body i input sig pk) {bytes : List UInt8} {I : Word → Prop}
    {m : Memory} (small : bytes.length < 2 ^ 31)
    (read : UserSpan permissions.readable a bytes.length) (backing : Span I a bytes.length)
    (away : ∀ {b : Word} {k : Nat}, 0x7b0000000000 ≤ b.toNat → b.toNat + k ≤ 0x7e0000000000 →
      DisjointRead b k a bytes.length)
    (contents : ∀ j (hj : j < bytes.length), m (a + word j) = bytes[j].toBitVec) :
    ScriptInput permissions I m old thread a (word bytes.length) bytes := by
  have size : (word bytes.length).toNat = bytes.length := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have tables {b : Word} {k : Nat} (high : 0x7b0000000000 ≤ b.toNat)
      (fits : b.toNat + k ≤ 0x7e0000000000) :
      OutsideTables b k a bytes.length btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase :=
    have low : 0x4000000 ≤ b.toNat := Nat.le_trans (by decide) high
    have top : b.toNat + k ≤ 2 ^ 64 := fits.trans (by decide)
    ⟨away high fits, Low.apart (by unfold Low; decide) low top,
      Low.apart (by unfold Low; decide) low top, Low.apart (by unfold Low; decide) low top⟩
  have parser := coded l (t := (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses))
    (by simp [code, engine])
  have next := coded l (t := (btcdAMD64NextBase, btcdAMD64Next))
    (by simp [code, OpCheckSig.texts])
  have nextLow := symbol_low (List.mem_append_left data
    (show (btcdAMD64NextBase, btcdAMD64Next) ∈ code by simp [code, OpCheckSig.texts]))
  have parserLow := symbol_low (List.mem_append_left data
    (show (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses) ∈ code by
      simp [code, engine]))
  exact {
    access := {
      layout := {
        parser := parser.2.1
        separate := parserLow.apart (by decide) (by decide)
        read := stack (fun _ l h => ⟨Nat.le_trans (by decide) l, h⟩) (by decide) (by decide)
        write := stack (fun _ l h => ⟨l, h⟩) (by decide) (by decide)
        next := next.2.1
        away := nextLow.apart (by decide) (by decide)
        spill := stack (fun _ l h => ⟨l, h⟩) (by decide) (by decide)
        reload := stack (fun _ l h => ⟨Nat.le_trans (by decide) l, h⟩) (by decide) (by decide) }
      guard := Low.read (by unfold Low; decide)
      guardFrame := Low.apart (by unfold Low; decide) (by decide) (by decide)
      guardSpill := Low.apart (by unfold Low; decide) (by decide) (by decide)
      tables := tables (by decide) (by decide)
      spill := tables (by decide) (by decide)
      separate := nextLow.apart (by decide) (by decide)
      barrier := Low.read (by unfold Low; decide)
      flag := Low.apart (by unfold Low; decide) (by decide) (by decide)
      flagSpill := Low.apart (by unfold Low; decide) (by decide) (by decide)
      lookup := fun j hj => ⟨Low.read (by unfold Low; decide), Low.read (by unfold Low; decide),
        read, (opcode_low _).read⟩
      recordRW := ⟨stack (fun _ l h => ⟨l, h⟩) (by decide) (by decide),
        stack (fun _ l h => ⟨Nat.le_trans (by decide) l, h⟩) (by decide) (by decide)⟩
      recordGuard := Low.apart (by unfold Low; decide) (by decide) (by decide)
      recordTables := tables (by decide) (by decide)
      recordFlag := Low.apart (by unfold Low; decide) (by decide) (by decide) }
    outside := tables (by decide) (by decide)
    backing := backing
    contents := contents
    fits := size.ge
    limit := by omega
    small := small }

/-- NewEngine can read a script in the example memory. The last push can be incomplete. -/
theorem script_input (l : Fits body i input sig pk) {bytes : List UInt8}
    (low : Low a bytes.length) (small : bytes.length ≤ 10000)
    (contents : ∀ j (hj : j < bytes.length),
      start body i input sig pk (a + word j) = bytes[j].toBitVec) :
    ScriptInput permissions live (start body i input sig pk) old thread a (word bytes.length)
      bytes :=
  script_anywhere l (by omega) low.read low.live (fun high fits =>
    low.apart (Nat.le_trans (by decide) high) (fits.trans (by decide))) contents

/-- A script with complete pushes is an input of the parser. -/
theorem parse_input (l : Fits body i input sig pk) {bytes : List UInt8}
    (low : Low a bytes.length) (small : bytes.length ≤ 10000) (parses : Spend.Parses bytes)
    (contents : ∀ j (hj : j < bytes.length),
      start body i input sig pk (a + word j) = bytes[j].toBitVec) :
    ParseInput permissions live (start body i input sig pk) old thread a (word bytes.length)
      bytes :=
  { script_input l low small contents with valid := parses }

/-- A word below the arena is a field of the caller. -/
private theorem field {m : Memory} {a v : Word} (low : Low a 8) (eq : readLE m a 8 = v) :
    Spend.Field (UserSpan permissions.readable) m old a v :=
  ⟨low.read, low.apart (by decide) (by decide), eq⟩

/-- The entry of the selected input in the table of inputs. -/
theorem slot_at (few : i ≤ 2 ^ 15) :
    (0x1000000 : Word) + (word i <<< 3) = 0x1000000 + word (8 * i) ∧
      Low ((0x1000000 : Word) + (word i <<< 3)) 8 := by
  have eq : (word i <<< 3 : Word) = word (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have pos : (0x1000000 + word (8 * i) : Word).toNat = 0x1000000 + 8 * i := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    change (0x1000000 + _) % _ = _
    omega
  refine ⟨by rw [eq], ?_⟩
  unfold Low
  rw [eq, pos]
  omega

/-- The record of the selected input. -/
private theorem record (l : Fits body i input sig pk) :
    readLE (start body i input sig pk) ((0x1000000 : Word) + (word i <<< 3)) 8 = 0x4000 ∧
      TxRecord.ScriptAt (start body i input sig pk) 0x4028 0xc000 sig.length ∧
        readLE (start body i input sig pk) 0x4048 8 = 0 := by
  have seen := l.complete
  have valid := seen.valid
  obtain ⟨slot, ⟨-, -, script, -, none, -⟩, -⟩ := seen.input i valid
  have same : body.inputs.val[i].scriptSig.code.val = sig := by
    have := (List.getElem?_eq_getElem valid).symm.trans l.selected
    rw [Option.some.inj this, l.script]
  rw [Spend.TxFixture.inputPtr, ite_eq_left rfl] at slot script none
  rw [Spend.TxFixture.inputScript, ite_eq_left rfl, same] at script
  rw [(slot_at (valid.le.trans seen.limits.inputs)).1]
  exact ⟨slot, script, none⟩

/-- The arguments of NewEngine. -/
def entry (l : Fits body i input sig pk) :
    Spend.Entry (UserSpan permissions.readable) (start body i input sig pk) old 0x2000 (word i) i
      body.inputs.val.length sig.length where
  slots := 0x1000000
  input := 0x4000
  script := 0xc000
  cap := word sig.length
  valid := l.complete.valid
  fits := l.bounds.inputs.trans_lt (by decide)
  index := rfl
  size := field (.inl (by decide)) l.complete.ins.2.1
  data := field (.inl (by decide)) l.complete.ins.1
  slot := field (slot_at (l.complete.valid.le.trans l.bounds.inputs)).2 (record l).1
  ptr := field (.inl (by decide)) (record l).2.1.1
  length := field (.inl (by decide)) (record l).2.1.2.1
  capacity := field (.inl (by decide)) (record l).2.1.2.2

/-- The witness of the selected input is empty. -/
theorem entry_witness (l : Fits body i input sig pk) : (entry l).WitnessFields live 0 where
  length := field (a := 0x4048) (.inl (by decide)) (record l).2.2
  fits := by decide
  sizeLive := Low.live (.inl (by decide))
  dataLive := Low.live (.inl (by decide))
  slotLive := (slot_at (l.complete.valid.le.trans l.bounds.inputs)).2.live
  lengthLive := Low.live (a := 0x4048) (.inl (by decide))

/-- The low half of a zero word is zero. -/
theorem read_zero {m : Memory} (zero : readLE m a 8 = 0) : readLE m a 4 = 0 :=
  (BitVec.or_eq_zero_iff.mp (BitVec.or_eq_zero_iff.mp
    (BitVec.or_eq_zero_iff.mp (BitVec.or_eq_zero_iff.mp zero).1).1).1).1

/-- A live range outside the frame of NewEngine lies below the arena. -/
theorem live_low (alive : Span live a n) (away : DisjointRead old 296 a n) (j : Nat) (hj : j < n) :
    (a + BitVec.ofNat 64 j).toNat < 0x4000000 := by
  rcases alive.2 j hj with low | high
  · exact low.1
  have := away j hj
  rw [BitVec.toNat_sub, show old.toNat = 0x7d0000000000 from rfl] at this
  omega

/-- It misses the arena and the stack. -/
theorem live_apart (alive : Span live a n) (away : DisjointRead old 296 a n)
    (high : 0x4000000 ≤ b.toNat) (fits : b.toNat + k ≤ 2 ^ 64) : DisjointRead b k a n := by
  intro j hj
  have := live_low alive away j hj
  rw [BitVec.toNat_sub]
  omega

/-- An object of the arena misses all frames. -/
theorem object_clear {ptr : Word} (low : ptr.toNat + n ≤ 0x7b0000000000) :
    ClearAt true old ptr n := by
  have one : (child old).toNat = 0x7cffffffff18 := by decide
  have two : (child old - 8).toNat = 0x7cffffffff10 := by decide
  have three : (child old - 40).toNat = 0x7cfffffffef0 := by decide
  have four : old.toNat = 0x7d0000000000 := by decide
  exact ⟨⟨apart (by omega) (by omega) (.inr (by omega)),
    apart (by omega) (by omega) (.inr (by omega)), apart (by omega) (by omega) (.inr (by omega))⟩,
    apart (by omega) (by omega) (.inr (by omega))⟩

/-- NewEngine can read both scripts of the example. -/
theorem both_scripts (l : Fits body i input sig pk) :
    ScriptInput permissions live (start body i input sig pk) old thread 0xc000 (word sig.length)
        sig ∧
      ScriptInput permissions live (start body i input sig pk) old thread 0x9000
        (word pk.length) pk := by
  have sigFit : (0xc000 : Word).toNat + sig.length ≤ 0xf000 := by
    have := l.sigSmall
    change 0xc000 + _ ≤ _
    omega
  have pkFit : (0x9000 : Word).toNat + pk.length ≤ 0xc000 := by
    have := l.pkSmall
    change 0x9000 + _ ≤ _
    omega
  have bytes {a : Word} {n : Nat} (low : a.toNat + n ≤ 0x4000000) (j : Nat) (lt : j < n) :
      start body i input sig pk (a + word j) =
        Spend.TxFixture.memory body i input sig pk segments (a + word j) := by
    refine ite_eq_left ?_
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨script_input l (.inl ⟨by decide, by omega⟩) l.sigSmall fun j lt =>
      (bytes (sigFit.trans (by decide)) j lt).trans (Spend.SplitFixture.unlockingWith l.front j lt),
    script_input l (.inl ⟨by decide, by omega⟩) l.pkSmall fun j lt =>
      (bytes (pkFit.trans (by decide)) j lt).trans (Spend.SplitFixture.lockingWith l.front j lt)⟩

/-- The linked code of NewEngine, its types and its frame. -/
theorem setup_at (l : Fits body i input sig pk) :
    Setup permissions live old (start body i input sig pk) := by
  have off : readLE (start body i input sig pk) btcdAMD64Barrier 4 = 0 := by
    have word : readLE (start body i input sig pk) btcdAMD64Barrier 8 = 0 :=
      word_loaded l (field_mem (by simp [fields]))
    exact read_zero word
  have image {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ code) :
      Loaded live old (start body i input sig pk) base text
        (UserSpan permissions.executable base text.size) := coded l mem
  have const {base : Word} {bytes : Array (BitVec 8)} (mem : (base, bytes) ∈ data) :
      Loaded live old (start body i input sig pk) base bytes
        (UserSpan permissions.readable base bytes.size) := described l mem
  exact {
    engine := image (by simp [code, engine])
    allocator := image (by simp [code, HashDriver.texts])
    engineType := const (by simp [data, constants])
    pairType := const (by simp [data, constants])
    flag := Low.read (by unfold Low; decide)
    protectedFlag := Low.live (by unfold Low; decide)
    separate := Low.apart (by unfold Low; decide) (by decide) (by decide)
    disabled := off
    frame := interval (by decide) fun x lo hi => .inr ⟨lo, hi⟩
    read := stack (fun _ l h => ⟨Nat.le_trans (by decide) l, h⟩) (by decide) (by decide)
    write := stack (fun _ l h => ⟨l, h⟩) (by decide) (by decide) }

/-- The tokenizer and its tables. -/
theorem parser_at (l : Fits body i input sig pk) :
    ParserImage permissions live (start body i input sig pk) old thread := by
  have guard : readLE (start body i input sig pk) (thread + 16) 8 = 0 :=
    word_loaded l (field_mem (by simp [fields]))
  have threadLow : Low (thread + 16) 8 := by unfold Low; decide
  have image {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ code) :
      Loaded live old (start body i input sig pk) base text
        (UserSpan permissions.executable base text.size) := coded l mem
  exact {
    parser := image (by simp [code, engine])
    next := image (by simp [code, OpCheckSig.texts])
    guard := threadLow.live
    apart := threadLow.apart (by decide) (by decide)
    room := by
      rw [guard]
      decide
    pointer := Low.live (by unfold Low; decide)
    records := Low.live (by unfold Low; decide)
    hits := Low.live (by unfold Low; decide)
    tables := tables l }

/-- The flags argument holds the consensus flags. -/
theorem flags_at : (registers flags i pk 8).truncate 32 = Spend.btcdFlagWord flags := by
  change ((Spend.btcdFlagWord flags).zeroExtend 64).truncate 32 = _
  simp

/-- The example memory meets all assumptions about the caller of NewEngine. -/
theorem caller (l : Fits body i input sig pk) (left : Spend.Parses sig) (right : Spend.Parses pk)
    (paired : flags.witness = true → flags.p2sh = true) :
    KeyCaller permissions live respond (start body i input sig pk) (registers flags i pk) f old 0
      0x400000 (pk := pk) (entry l) flags := by
  have used : arena.used (start body i input sig pk) = 0 := by
    have zero : Segment.field counter 0 ∈ segments := field_mem (by simp [fields])
    rw [GoBump.used, show arena.slot = counter from rfl, word_loaded l zero]
    exact Nat.min_eq_right (Nat.zero_le _)
  have image {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ code) :
      Loaded live old (start body i input sig pk) base text
        (UserSpan permissions.executable base text.size) := coded l mem
  have const {base : Word} {bytes : Array (BitVec 8)} (mem : (base, bytes) ∈ data) :
      Loaded live old (start body i input sig pk) base bytes
        (UserSpan permissions.readable base bytes.size) := described l mem
  exact {
    top := rfl
    zero := ⟨rfl, rfl⟩
    link := ⟨by
      rw [show registers flags i pk 4 = old + 200 from rfl,
        high_zero (by decide) (by decide) (by decide)]
      decide, by decide⟩
    mask := flags_at
    size := rfl
    unlocking := { (both_scripts l).1 with valid := left }
    locking := { (both_scripts l).2 with valid := right }
    source :=
      have low : Low 0x2000 64 := .inl (by decide)
      ⟨low.read, low.live, low.apart (by decide) (by decide)⟩
    witness := fun on => ⟨paired on, entry_witness l, image (by simp [code, engine]),
      image (by simp [code, engine])⟩
    setup := setup_at l
    parser := parser_at l
    stack := ⟨image (by simp [code, Wire.lendTexts]), const (by
      simp [data, constants, GoElement.base, GoElement.image])⟩
    engine := ⟨image (by simp [code, engine]), image (by simp [code, engine]),
      image (by simp [code, engine])⟩
    dispatch := ⟨image (by simp [code, engine]), image (by simp [code, engine]),
      const (by simp [data, constants]), Low.read (by unfold Low; decide)⟩
    checks := ⟨⟨image (by simp [code, engine]), image (by simp [code, OpCheckSig.texts]),
        const (by simp [data, constants])⟩,
      ⟨image (by simp [code, engine]), image (by simp [code, engine]),
        image (by simp [code, OpCheckSig.texts])⟩⟩
    free := fun a n alive away => ⟨⟨away, live_apart alive away (by decide) (by decide),
      live_apart alive away (by decide) (by decide)⟩,
      live_apart alive away (by decide) (by decide)⟩
    objects := objects used
    apart := fun vm pair t via => by
      obtain ⟨rfl, rfl, -⟩ := pair_place used via
      exact ⟨object_clear (by decide), object_clear (by decide)⟩
    allocations := allocations used }

end BtcLean.Impl.ISA.X86.Model
