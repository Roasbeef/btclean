import BtcLean.Impl.ISA.RV64.SpendState

/-!
  # The code of a P2SH spend is loaded in the concrete memory on RV64

  Checked claims:
  * Every code range is executable and loaded, and every type is loaded.
  * The assumptions about NewEngine, the parser, the opcode loop and the
    handlers hold in the concrete memory.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word record LiveTables)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime

variable {unlocking locking : List UInt8} {wit : Wit} {t : Word × Array (BitVec 8)}
  {a x : Word} {n : Nat}

/-- Everything can be read. -/
theorem readable (fits : a.toNat + n ≤ 2 ^ 64) : Span access.readable a n :=
  ⟨fits, fun _ _ => trivial⟩

private theorem code_texts : ∀ t ∈ Digest.codeParts ++ code,
    t.1.toNat % 2 = 0 ∧ t.1.toNat + t.2.size ≤ 0xa00000 := by
  decide +kernel

private theorem text (at_ : t ∈ Digest.codeParts ++ code) : TextAccess access t.1 t.2.size := by
  obtain ⟨even, fits⟩ := code_texts t at_
  refine ⟨even, by omega, fun i hi => ?_⟩
  change (t.1 + BitVec.ofNat 64 i).toNat < 0xa00000
  rw [Pinned.place (n := t.2.size) (by omega) hi]
  omega

private theorem code_piece (at_ : t ∈ Digest.codeParts ++ code) :
    t ∈ pieces unlocking locking wit := by
  refine List.mem_append_left _ ?_
  rcases List.mem_append.mp at_ with hash | own
  · exact List.mem_append_left _ (Digest.parts (List.mem_append_left _ hash))
  · exact List.mem_append_right _ (List.mem_append_left _ own)

private theorem data_piece (at_ : t ∈ Digest.constantParts ++ data) :
    t ∈ pieces unlocking locking wit := by
  refine List.mem_append_left _ ?_
  rcases List.mem_append.mp at_ with hash | own
  · exact List.mem_append_left _ (Digest.parts (List.mem_append_right _ hash))
  · exact List.mem_append_right _ (List.mem_append_right _ own)

section

variable (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)

include one two

/-- Each code range is linked. -/
theorem code_linked (at_ : t ∈ Digest.codeParts ++ code) :
    Linked access Input (mem unlocking locking wit) t :=
  ⟨text at_, piece_input (wit := wit) one two (code_piece at_),
    piece_mapped one two (code_piece at_)⟩

/-- Each code range is loaded. -/
theorem code_loaded (at_ : t ∈ Digest.codeParts ++ code) :
    Loaded Input old (mem unlocking locking wit) t.1 t.2 (TextAccess access t.1 t.2.size) :=
  have span := piece_input (wit := wit) one two (code_piece at_)
  ⟨piece_mapped one two (code_piece at_), text at_, span, off_frame span (by decide) (by decide)⟩

/-- Each type and each table is loaded. -/
theorem data_loaded (at_ : t ∈ Digest.constantParts ++ data) :
    Loaded Input old (mem unlocking locking wit) t.1 t.2 (Span access.readable t.1 t.2.size) :=
  have span := piece_input (wit := wit) one two (data_piece at_)
  ⟨piece_mapped one two (data_piece at_), readable span.1, span,
    off_frame span (by decide) (by decide)⟩

/-- The same facts in another form. -/
theorem data_held {base : Word} {image : Array (BitVec 8)}
    (at_ : (base, image) ∈ Digest.constantParts ++ data) :
    Span access.readable base image.size ∧ Span Input base image.size ∧
      Mapped base image (mem unlocking locking wit) :=
  have h := data_loaded one two at_
  ⟨h.2.1, h.2.2.1, h.1⟩

end

/-- The inputs are part of what the runtime protects. -/
theorem _root_.BtcLean.Impl.ISA.RV64.NewEngine.Loaded.live {m : Memory} {base : Word}
    {image : Array (BitVec 8)} {allowed : Prop} (h : Loaded Input old m base image allowed) :
    Loaded Live old m base image allowed :=
  ⟨h.1, h.2.1, h.2.2.1.mono fun _ => .inl, h.2.2.2⟩

section

variable (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)

include one two

/-- Each code range is loaded for the runtime. -/
theorem code_live {base : Word} {image : Array (BitVec 8)}
    (at_ : (base, image) ∈ Digest.codeParts ++ code) :
    Loaded Live old (mem unlocking locking wit) base image (TextAccess access base image.size) :=
  (code_loaded one two at_).live

/-- Each type and each table is loaded for the runtime. -/
theorem data_live {base : Word} {image : Array (BitVec 8)}
    (at_ : (base, image) ∈ Digest.constantParts ++ data) :
    Loaded Live old (mem unlocking locking wit) base image
      (Span access.readable base image.size) :=
  (data_loaded (wit := wit) one two at_).live

end

/-- Find an entry in a list. -/
macro (name := pickEntry) "pick_entry" : tactic => `(tactic|
  with_reducible repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

set_option hygiene false in
/-- Find a range in the lists of the memory. -/
macro (name := pickImage) "pick_image" : tactic => `(tactic| first
  | (apply List.mem_append_right; delta code; pick_entry; done)
  | (apply List.mem_append_right; delta data; pick_entry; done)
  | (apply List.mem_append_left
     simp only [Digest.constantParts, HashDriver.constants, Wire.closureTables, Wire.tagTables,
         Digest.codeParts,
        HashDriver.texts, Wire.closureTexts, Wire.encodeTexts, Wire.tagTexts,
        Wire.borrowTexts, Wire.deferTexts, Wire.texts,
        List.cons_append, List.nil_append]
     pick_entry
     done))

private theorem opcodes_count : btcdRV64Opcodes.size = 256 := by decide +kernel

private theorem ofFn_get {n k : Nat} (f : Fin n → BitVec 8) (h : k < n) :
    (Array.ofFn f)[k]! = f ⟨k, h⟩ := by
  rw [getElem!_pos _ _ (by rw [Array.size_ofFn]; exact h), Array.getElem_ofFn]

attribute [local irreducible] btcdRV64Opcodes in
private theorem opcode_byte {i j : Nat} (hi : i < 256) (hj : j < 32) :
    opcodeBytes[i * 32 + j]! = (btcdRV64Opcodes[i]! >>> (8 * j)).truncate 8 := by
  refine (ofFn_get _ (by omega)).trans ?_
  dsimp only
  rw [show (i * 32 + j) / 32 = i by omega, show (i * 32 + j) % 32 = j by omega]

attribute [local irreducible] opcodeBytes btcdRV64Opcodes

section

variable (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)

include one two

/-- The opcode table is in memory. -/
theorem opcodes_mapped : Mapped btcdRV64OpcodesBase opcodeBytes (mem unlocking locking wit) :=
  piece_mapped one two (t := (btcdRV64OpcodesBase, opcodeBytes))
    (List.mem_append_right _ (List.mem_cons_self ..))

/-- The records of the opcodes are in memory. -/
theorem records_mapped :
    Tokenizer.RecordsMapped btcdRV64OpcodesBase btcdRV64Opcodes (mem unlocking locking wit) := by
  intro i hi j hj
  have small : i < 256 := opcodes_count ▸ hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← opcode_byte small hj]
  exact opcodes_mapped one two _ (by rw [opcodes_size]; omega)

/-- Each range of the last list is in memory. -/
theorem spend_mapped (at_ : t ∈ spend unlocking locking wit) :
    Mapped t.1 t.2 (mem unlocking locking wit) ∧ Span Input t.1 t.2.size :=
  have here := List.mem_append_right _ (List.mem_cons_of_mem _ at_)
  ⟨piece_mapped one two here, piece_input (wit := wit) one two here⟩

/-- The tables of the tokenizer. -/
theorem tables_live :
    LiveTables (mem unlocking locking wit) btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase := by
  refine Tokenizer.live_rv64 ?_ (records_mapped one two)
    (data_loaded (wit := wit) one two (t := (btcdRV64SuccessBase, btcdRV64Success))
      (by pick_image)).1
  have held := (data_loaded (wit := wit) one two
    (t := (btcdRV64Slot, Pinned.words [btcdRV64OpcodesBase])) (by pick_image)).1
  simpa using Pinned.read_words held (i := 0) Nat.one_pos

/-- The write barrier is off. -/
theorem barrier_off : readLE (mem unlocking locking wit) btcdRV64Barrier 4 = 0 := by
  have held := (data_loaded (wit := wit) one two
    (t := (btcdRV64Barrier, #[0, 0, 0, 0])) (by pick_image)).1
  have each (i : Nat) (hi : i < 4) :
      mem unlocking locking wit (btcdRV64Barrier + BitVec.ofNat 64 i) = 0 := by
    rw [held i hi]
    interval_cases i <;> rfl
  have first := each 0 (by decide)
  rw [BitVec.add_zero] at first
  simp [readLE, each, first]

/-- The stack guard is zero. -/
theorem guard_zero : readLE (mem unlocking locking wit) (thread + 16) 8 = 0 := by
  have held := (spend_mapped (wit := wit) one two (t := (0x30000010, Pinned.words [0]))
    (List.mem_cons_self ..)).1
  exact (congrArg (fun a => readLE (mem unlocking locking wit) a 8) (by decide)).trans
    (Pinned.read_words held (i := 0) Nat.one_pos)

/-- The assumptions about the constructor. -/
theorem setup : Setup access Live old (mem unlocking locking wit) where
  engine := code_live one two (by pick_image)
  jump := code_live one two (by pick_image)
  allocator := code_live one two (by pick_image)
  engineType := data_live one two (by pick_image)
  pairType := data_live one two (by pick_image)
  flag := ⟨by decide, readable (by decide)⟩
  protectedFlag := (Low.input (by decide)).mono fun _ => .inl
  separate := off_frame (Low.input (by decide)) (by decide) (by decide)
  disabled := barrier_off one two
  frame := by
    refine ⟨⟨by decide, fun i hi => .inr (.inl ?_)⟩, ⟨by decide, fun i hi => .inr (.inr ?_)⟩⟩ <;>
    · rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
  read := readable (by decide)
  write := ⟨by decide, fun i hi => by
    change 0x10000100 ≤ (old + BitVec.ofNat 64 i).toNat
    rw [Pinned.place (n := 296) (by decide) hi]
    exact Nat.le_add_right_of_le (by decide)⟩
  aligned := by decide

/-- The assumptions about the parser. -/
theorem parser : ParserImage access Live (mem unlocking locking wit) old thread where
  parser := code_live one two (by pick_image)
  next := code_live one two (by pick_image)
  guard := (high_input (by decide) (by decide)).mono fun _ => .inl
  apart := off_frame (high_input (by decide) (by decide)) (by decide) (by decide)
  room := by rw [guard_zero one two]; decide
  pointer := (Low.input (by decide)).mono fun _ => .inl
  records := (Low.input (by decide)).mono fun _ => .inl
  hits := (Low.input (by decide)).mono fun _ => .inl
  tables := tables_live one two

/-- The assumptions about the allocation of stacks. -/
theorem stack : StackSetup access Live old (mem unlocking locking wit) :=
  ⟨code_live one two (by pick_image), code_live one two (by pick_image),
    data_live one two (by pick_image)⟩

/-- The code between the scripts. -/
theorem tools : ScriptHash.Tools access Input (mem unlocking locking wit) where
  step := code_linked one two (by pick_image)
  check := code_linked one two (by pick_image)
  pop := code_linked one two (by pick_image)
  nip := code_linked one two (by pick_image)
  parser := code_linked one two (by pick_image)
  token := code_linked one two (by pick_image)
  growJump := code_linked one two (by pick_image)
  grow := code_linked one two (by pick_image)
  makeJump := code_linked one two (by pick_image)
  make := code_linked one two (by pick_image)
  get := code_linked one two (by pick_image)
  set := code_linked one two (by pick_image)
  drop := code_linked one two (by pick_image)
  boxJump := code_linked one two (by pick_image)
  box := code_linked one two (by pick_image)
  error := data_held one two (by pick_image)
  desc := data_held one two (by pick_image)
  barrier := ⟨Low.input (by decide), ⟨by decide, readable (by decide)⟩, barrier_off one two⟩

/-- The code of OP_HASH160 and OP_EQUAL. -/
theorem handlers : ScriptHash.Handlers access Input (mem unlocking locking wit) where
  hash := code_linked one two (by pick_image)
  equal := code_linked one two (by pick_image)
  nip := code_linked one two (by pick_image)
  newJump := code_linked one two (by pick_image)
  new := code_linked one two (by pick_image)
  digest := code_linked one two (by pick_image)
  compareJump := code_linked one two (by pick_image)
  compare := code_linked one two (by pick_image)
  array := data_held one two (by pick_image)
  byte := data_held one two (by pick_image)
  barrier := ⟨Low.input (by decide), ⟨by decide, readable (by decide)⟩, barrier_off one two⟩

/-- The code of the opcodes loop. -/
theorem loop : Execute.Images access Live old (mem unlocking locking wit) :=
  ⟨code_live one two (by pick_image), code_live one two (by pick_image),
    code_live one two (by pick_image)⟩

/-- The code of OP_EQUALVERIFY. -/
theorem verify : ScriptHash.VerifyCode access Input (mem unlocking locking wit) where
  outer := code_linked one two (by pick_image)
  helper := code_linked one two (by pick_image)
  pop := code_linked one two (by pick_image)
  nip := code_linked one two (by pick_image)
  joinJump := code_linked one two (by pick_image)
  join := code_linked one two (by pick_image)
  boxJump := code_linked one two (by pick_image)
  box := code_linked one two (by pick_image)
  error := data_held one two (by pick_image)
  record := by
    have field (off : Nat) (fits : off + 8 ≤ 32) :
        readLE (mem unlocking locking wit) (record btcdRV64OpcodesBase 136 +
          BitVec.ofNat 64 off) 8 = (btcdRV64Opcodes[136]! >>> (8 * off)).truncate 64 :=
      Tokenizer.RecordsMapped.read (records_mapped one two) 136 (by decide +kernel) off fits
    exact ⟨readable (by decide), Low.input (by decide),
      (field 8 (by decide)).trans (by decide +kernel),
      (field 16 (by decide)).trans (by decide +kernel)⟩
  text := ⟨readable (by decide), readable (by decide)⟩

end

end BtcLean.Impl.ISA.RV64.Example
