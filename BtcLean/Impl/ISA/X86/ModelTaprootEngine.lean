import BtcLean.Impl.ISA.LoopKeyRule
import BtcLean.Impl.ISA.X86.EngineBase
import BtcLean.Impl.ISA.X86.EngineLookupInput
import BtcLean.Impl.ISA.X86.LoopModelImage
import BtcLean.Impl.ISA.X86.ModelEngine
import BtcLean.Impl.ISA.X86.ModelTaprootMemory

/-!
  # The caller of NewEngine for a Taproot key spend in the example on x86-64

  The memory for a key spend meets the assumptions about the caller, the linked
  program and the runtime until NewEngine returns. The fetcher is an interface
  value on the stack of the caller. Its object is the record of the output that
  the signed input spends.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Spend (versionOneScript)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Script (SpendContext)

variable {body : TxBody} {i n k depth : Nat} {input : TxIn} {pk key : List UInt8} {a b x : Word}
  {items : List (List UInt8)} {outs : List TxOut} {amount : Word} {flags : Script.Flags}
  {f : Flags} {ctx : SpendContext}

/-- The registers of the caller. The cached hashes and the amount are two more arguments. -/
def keyRegisters (flags : Script.Flags) (i : Nat) (pk : List UInt8) (amount : Word) (j : Nat) :
    Word :=
  if j = 10 then WitnessFixture.cache ledge else if j = 11 then amount else registers flags i pk j

/-- A word of the first example outside the slice of the witness has its old value. -/
theorem minted_read (r : Room ledge items) (low : Low a n)
    (away : a.toNat + n ≤ 0x4040 ∨ 0x4058 ≤ a.toNat) :
    readLE (minted body i input pk items outs amount) a n =
      readLE (start body i input [] pk) a n := by
  unfold Low at low
  exact Spend.TxRead.Spans.keep (P := fun x => x.toNat < 0x4000000 ∧
    (x.toNat < 0x4040 ∨ 0x4058 ≤ x.toNat)) (fun _ h => minted_low r (by omega) h.2)
    (interval (by omega) fun x lo hi => by omega)

/-- A range below the arena is among the bytes that the caller relies on. -/
theorem low_lasts (low : Low a n) : Span lasts a n := low.live.mono fun _ => .inl

/-- A field of the caller below the arena. -/
private theorem kept_field {v : Word} (r : Room ledge items) (low : Low a 8)
    (away : a.toNat + 8 ≤ 0x4040 ∨ 0x4058 ≤ a.toNat)
    (h : Spend.Field (UserSpan permissions.readable) (start body i input [] pk) old a v) :
    Spend.Field (UserSpan permissions.readable) (minted body i input pk items outs amount) old a
      v :=
  ⟨h.1, h.2.1, (minted_read r low away).trans h.2.2⟩

/-- The arguments of NewEngine. -/
def keyArguments (l : Fits body i input [] pk) (r : Room ledge items) :
    Spend.Entry (UserSpan permissions.readable) (minted body i input pk items outs amount) old
      0x2000 (word i) i body.inputs.val.length ([] : List UInt8).length where
  slots := 0x1000000
  input := 0x4000
  script := 0xc000
  cap := 0
  valid := l.complete.valid
  fits := l.bounds.inputs.trans_lt (by decide)
  index := rfl
  size := kept_field r (.inl (by decide)) (.inl (by decide)) (entry l).size
  data := kept_field r (.inl (by decide)) (.inl (by decide)) (entry l).data
  slot := by
    obtain ⟨place, low⟩ := slot_at (l.complete.valid.le.trans l.bounds.inputs)
    refine kept_field r low (.inr ?_) (entry l).slot
    have few := l.bounds.inputs
    have lt := l.complete.valid
    rw [place, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    change 0x4058 ≤ (0x1000000 + _) % _
    omega
  ptr := kept_field r (.inl (by decide)) (.inl (by decide)) (entry l).ptr
  length := kept_field r (.inl (by decide)) (.inl (by decide)) (entry l).length
  capacity := kept_field r (.inl (by decide)) (.inl (by decide)) (entry l).capacity

/-- The length of the witness. -/
private theorem key_witness (l : Fits body i input [] pk) (r : Room ledge items) :
    (keyArguments (outs := outs) (amount := amount) l r).WitnessFields lasts items.length where
  length := by
    have number : readLE (minted body i input pk items outs amount) (0x4040 + 8) 8 =
        word items.length := (WitnessFixture.slice_at (minted_witness r)).2.1
    rw [show (0x4040 + 8 : Word) = 0x4048 from rfl] at number
    have low : Low 0x4048 8 := .inl (by decide)
    change Spend.Field _ _ old 0x4048 _
    exact ⟨low.read, low.apart (by decide) (by decide), number⟩
  fits := by
    have := r.2.2.1
    omega
  sizeLive := low_lasts (.inl (by decide))
  dataLive := low_lasts (.inl (by decide))
  slotLive := low_lasts (slot_at (l.complete.valid.le.trans l.bounds.inputs)).2
  lengthLive := low_lasts (a := 0x4048) (.inl (by decide))

/-- Linked code. -/
private theorem key_code {t : Word × Array (BitVec 8)} (l : Fits body i input [] pk)
    (r : Room ledge items) (mem : t ∈ code) :
    Loaded lasts old (minted body i input pk items outs amount) t.1 t.2
      (UserSpan permissions.executable t.1 t.2.size) := by
  have h := coded l mem
  have root := linked_root l mem
  exact ⟨fun j lt => (minted_rooted r (root.2.1.2 j lt)).2.trans (h.1 j lt), h.2.1,
    h.2.2.1.mono fun _ => .inl, h.2.2.2⟩

/-- Linked constants. -/
theorem key_data {t : Word × Array (BitVec 8)} (l : Fits body i input [] pk)
    (r : Room ledge items) (mem : t ∈ data) :
    Loaded lasts old (minted body i input pk items outs amount) t.1 t.2
      (UserSpan permissions.readable t.1 t.2.size) := by
  have h := described l mem
  have root := constant_root l mem
  exact ⟨fun j lt => (minted_rooted r (root.2.1.2 j lt)).2.trans (h.1 j lt), h.2.1,
    h.2.2.1.mono fun _ => .inl, h.2.2.2⟩

/-- A script below the stack is an input of the parser. -/
private theorem key_parse {bytes : List UInt8} {cap : Word}
    (h : ParseInput permissions live (start body i input [] pk) old thread a cap bytes)
    (r : Room ledge items) (low : a.toNat + bytes.length ≤ 0xf000) (up : 0x4058 ≤ a.toNat) :
    ParseInput permissions lasts (minted body i input pk items outs amount) old thread a cap
      bytes := {
  h with
  backing := h.backing.mono fun _ => .inl
  contents := fun j lt => by
    have at_ : (a + word j).toNat = a.toNat + j := by
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega
    exact (minted_low r (by omega) (by omega)).trans (h.contents j lt) }

/-- No word of the arena is in use at the start. -/
theorem minted_used (l : Fits body i input [] pk) (r : Room ledge items) :
    arena.used (minted body i input pk items outs amount) = 0 := by
  have same : readLE (minted body i input pk items outs amount) counter 8 =
      readLE (start body i input [] pk) counter 8 :=
    Spend.TxRead.Spans.keep (P := fun x => 0x4058 ≤ x.toNat ∧ x.toNat < 0x4000000)
      (fun _ h => minted_low r (by omega) (.inr h.1))
      (interval (by decide) fun x lo hi => ⟨Nat.le_trans (by decide) lo, hi.trans (by decide)⟩)
  rw [GoBump.used, show arena.slot = counter from rfl, same]
  exact start_used l

/-- The example memory meets the assumptions about the caller, the program and the runtime. -/
theorem minted_engine (l : Fits ctx.tx.body i input [] pk) (r : Room ledge items)
    (index : ctx.index = i) (right : Spend.Parses pk) (own : ctx.tx.inputWitness i = items)
    (paired : flags.witness = true → flags.p2sh = true) :
    EngineBase permissions lasts Stored respond (seat depth)
      (minted ctx.tx.body i input pk items outs amount) (keyRegisters flags i pk amount) f old 0
      0x400000 (sig := []) (pk := pk) (keyArguments l r) flags ctx := by
  have c := caller (f := f) l Spend.parses_nil right paired
  obtain ⟨spans, sized, aligned, text, -, -⟩ := posted_below
    (m := minted ctx.tx.body i input pk items outs amount) l fun x low away =>
      minted_low r (by omega) away
  have used := minted_used (outs := outs) (amount := amount) l r
  have image {base : Word} {text : Array (BitVec 8)} (mem : (base, text) ∈ code) :
      Loaded lasts old (minted ctx.tx.body i input pk items outs amount) base text
        (UserSpan permissions.executable base text.size) := key_code l r mem
  have const {base : Word} {bytes : Array (BitVec 8)} (mem : (base, bytes) ∈ data) :
      Loaded lasts old (minted ctx.tx.body i input pk items outs amount) base bytes
        (UserSpan permissions.readable base bytes.size) := key_data l r mem
  have opcodes := (loop_image_root l).signing.opcodes.steady (J := Stored)
    (heap := minted ctx.tx.body i input pk items outs amount) fun _ h => minted_rooted r h
  have small := l.pkSmall
  exact {
    top := rfl
    zero := ⟨rfl, rfl⟩
    link := ⟨by
      have same : readLE (minted ctx.tx.body i input pk items outs amount) (old + 200) 8 =
          readLE (start ctx.tx.body i input [] pk) (old + 200) 8 :=
        Spend.TxRead.Spans.keep (P := fun x => 0x4058 ≤ x.toNat ∧ x.toNat < 0x7d00000000d0)
          (fun _ h => minted_low r h.2 (.inr h.1))
          (interval (by decide) fun x lo hi => ⟨Nat.le_trans (by decide) lo, hi⟩)
      rw [show keyRegisters flags i pk amount 4 = old + 200 from rfl, same,
        high_zero (by decide) (by decide) (by decide)]
      decide, by decide⟩
    mask := c.mask
    cache := rfl
    size := rfl
    unlocking := key_parse (a := 0xc000) c.unlocking r (by decide) (by decide)
    locking := key_parse c.locking r (by change 0x9000 + _ ≤ _; omega)
      (by change _ ≤ 0x9000; decide)
    short := ⟨Nat.zero_le _, l.pkSmall⟩
    source := ⟨c.source.1, c.source.2.1.mono fun _ => .inl, c.source.2.2⟩
    witness := fun on => ⟨paired on, own ▸ key_witness l r, image (by simp [code, engine]),
      image (by simp [code, engine]), image (by simp [code, engine]),
      image (by simp [code, engine]), image (by simp [code, engine])⟩
    setup := {
      engine := image (by simp [code, engine])
      allocator := image (by simp [code, HashDriver.texts])
      engineType := const (by simp [data, constants])
      pairType := const (by simp [data, constants])
      flag := c.setup.flag
      protectedFlag := c.setup.protectedFlag.mono fun _ => .inl
      separate := c.setup.separate
      disabled := opcodes.off
      frame := c.setup.frame.mono fun _ => .inl
      read := c.setup.read
      write := c.setup.write }
    parser := {
      parser := image (by simp [code, engine])
      next := image (by simp [code, OpCheckSig.texts])
      guard := c.parser.guard.mono fun _ => .inl
      apart := c.parser.apart
      room := by
        have low : Low (thread + 16) 8 := by unfold Low; decide
        change (readLE (minted ctx.tx.body i input pk items outs amount) (thread + 16) 8).toNat < _
        rw [minted_read r low (.inr (by decide))]
        exact c.parser.room
      pointer := c.parser.pointer.mono fun _ => .inl
      records := c.parser.records.mono fun _ => .inl
      hits := c.parser.hits.mono fun _ => .inl
      tables := opcodes.live }
    scanner := ⟨image (by simp [code, engine]), fun op => Low.read (opcode_first op)⟩
    stack := ⟨image (by simp [code, Wire.lendTexts]), const (by
      simp [data, constants, GoElement.base, GoElement.image])⟩
    free := lasts_clear
    objects := objects used fun _ => lasts_busy
    engine := fun vm t via => by
      obtain ⟨rfl, -⟩ := object_place via used (by decide) (fun _ => lasts_busy) (by decide)
      exact object_clear (by decide)
    array := fun vm pair t via => by
      obtain ⟨rfl, rfl, -⟩ := pair_place used via fun _ => lasts_busy
      exact object_clear (by decide)
    allocations := allocations used fun _ => lasts_busy
    inputs := fun _ => stored_lasts
    scripts := ⟨⟨(by decide : (0xc000 : Word).toNat + 0 ≤ 2 ^ 64), nofun⟩,
      (Low.stored (a := 0x9000) (.inl ⟨by decide, by change 0x9000 + _ ≤ _; omega⟩)).mono
        fun _ h => h.2⟩
    spans := spans
    lined := aligned
    sized := sized
    body := ⟨text.symm, index.symm⟩
    area := ⟨rfl, (by decide : 64 ≤ 152)⟩ }

end BtcLean.Impl.ISA.X86.Model
