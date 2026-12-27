import BtcLean.Impl.ISA.GoBump
import BtcLean.Impl.ISA.LoopGiven

/-!
  # A concrete state at the entry of an opcode

  The contract of an opcode assumes many facts about one memory. Together they
  would be worthless if no memory could meet them. This module gives one that
  does. The script is `OP_1 OP_IF OP_DUP OP_ENDIF` with one item on the stack,
  and the next opcode is OP_DUP, inside the open conditional.

  Checked claims:
  * One memory, one heap and one set of inputs meet every assumption.
-/

namespace BtcLean.Impl.ISA.Loop.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState Flags SignatureChecker)

/-- The type assertion of the heap model. The loop does not use it. -/
def assertion : GoAssert := ⟨[0x1000, 0x1100], 0x500, 0, 0x600⟩

/-- A heap with one arena of 512 KiB. -/
def arena : GoBump assertion where
  first := 0x1000
  last := 0x1100
  slot := 0x1200
  cache := 0x1300
  table := 0x1400
  low := 0x2000
  size := 0x10000
  floor := 0x90000
  cells := rfl
  aligned := by decide
  order := by decide
  stop := by decide

/-- Code lies below the records of the heap. Everything else can be written. -/
def access : Permissions where
  executable x := x.toNat < 0x1000
  readable _ := True
  writable x := 0x1000 ≤ x.toNat
  protectedCode x one two := absurd one (by omega)

/-- The script. -/
def script : List UInt8 := [0x51, 0x51, 0x63, 0x76, 0x68]

/-- The checker refuses every signature and every lock time. -/
def checker : SignatureChecker :=
  ⟨fun _ _ _ _ => false, fun _ _ _ => .error .schnorrSig, fun _ => false, fun _ => false⟩

/-- The objects of the loop. -/
def place : Place :=
  ⟨0xC0000, 0xD0000, 0xE0000, 0xF0000, 2, 1, 0xF0100, 5, 0, 1003⟩

/-- The run of the script. An opcode may use 256 bytes of heap and 1024 bytes
of stack. -/
def job : Job where
  p := access
  H := arena.heap
  ctx := ⟨Flags.all, .base, checker, script⟩
  pl := place
  extra _ _ := True
  steady _ _ _ _ _ _ := trivial
  fee := 256
  need := 1024

/-- The first addresses and the sizes of the inputs: the stack bound of the
goroutine, the words of the engine that never change, the record and the bytes of the
script, and the item on the stack. -/
def inputs : List (Nat × Nat) :=
  [(0xB0010, 8), (0xC0000, 128), (0xC0120, 8), (0xC0130, 24), (0xC0150, 16), (0xC01A0, 8),
    (0xC01B0, 8), (0xF0018, 24), (0xF0100, 5), (0xF0200, 1)]

/-- An address of an input. -/
def Fixed (x : Word) : Prop := ∃ r ∈ inputs, r.1 ≤ x.toNat ∧ x.toNat < r.1 + r.2

/-- OP_DUP in the open conditional. -/
def visit : Visit where
  op := 0x76
  data := ⟨0, 0, []⟩
  next := 4
  st := ⟨[[1]], [], [true], 2, 3, none, 0⟩
  a := ⟨0xA0000, 0x8000, 48⟩
  g := 0xB0000
  I := Fixed
  conds := 0xF0300
  room := 2

/-- The words in memory with their addresses and widths. Every other byte is
zero. -/
def words : List (Word × Nat × Word) :=
  [(0xB0010, 8, 0x90000), (0xC0000, 4, Spend.flagWord Flags.all), (0xC0080, 8, 0xF0000),
    (0xC0088, 8, 2), (0xC0098, 8, 1), (0xC00CC, 4, 4), (0xC00D0, 4, 3), (0xC0120, 8, 0xD0000),
    (0xC0128, 8, 1), (0xC0130, 8, 1003), (0xC0140, 8, 0xE0000), (0xC0150, 8, 1000),
    (0xC0160, 8, 0xF0300), (0xC0168, 8, 1), (0xC0170, 8, 2), (0xC0178, 8, 2),
    (0xD0000, 8, 0xF0200), (0xD0008, 8, 1), (0xD0010, 8, 1), (0xF0018, 8, 0xF0100),
    (0xF0020, 8, 5), (0xF0028, 8, 5), (0xF0100, 8, 0x6876635151), (0xF0200, 1, 1),
    (0xF0300, 8, 1)]

/-- The memory. -/
def memory : Memory := words.foldl (fun m q => storeLE q.2.1 m q.1 q.2.2) fun _ => 0

/-- A range of addresses between two numbers. -/
private theorem range {P : Word → Prop} {b : Word} {n : Nat} (fits : b.toNat + n < 2 ^ 64)
    (all : ∀ x : Word, b.toNat ≤ x.toNat → x.toNat < b.toNat + n → P x) : Span P b n := by
  refine ⟨by omega, fun i lt => all _ ?_ ?_⟩ <;>
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

/-- A range of inputs. -/
private theorem input {b : Word} {n : Nat} (r : Nat × Nat) (mem : r ∈ inputs)
    (low : r.1 ≤ b.toNat) (high : b.toNat + n ≤ r.1 + r.2) (small : r.1 + r.2 < 2 ^ 64) :
    Span Fixed b n :=
  range (by omega) fun x one two => ⟨r, mem, by omega, by omega⟩

/-- No part of the arena is in use. -/
private theorem empty : arena.used memory = 0 := by
  have : (readLE memory arena.slot 8).toNat = 0 := by decide +kernel
  rw [GoBump.used, this]
  rfl

/-- The bytes in use. -/
private theorem live {x : Word} : arena.heap.live memory x ↔
    x.toNat < 0x2000 ∨ 0x82000 ≤ x.toNat := by
  change x.toNat < arena.low + 8 * arena.used memory ∨ arena.low + 8 * arena.size ≤ x.toNat ↔ _
  rw [empty]
  rfl

/-- The records of the heap lie below the arena. -/
private theorem below {x : Word} (h : arena.heap.records x) : x.toNat < 0x2000 := by
  change arena.Record x at h
  simp only [GoBump.Record, arena, BitVec.reduceToNat] at h
  omega

/-- An address above the stack bound is safe. -/
private theorem safe {x : Word} (h : 0xA0000 ≤ x.toNat) :
    arena.heap.Safe visit.a.sp memory x :=
  ⟨live.mpr (by omega), fun mine => by have := below mine; omega, .inr h⟩

/-- An address above the argument slots lies outside the stack area. -/
private theorem off {x : Word} (h : 0xA0030 ≤ x.toNat) (high : x.toNat < 2 ^ 32) :
    visit.a.Off x := by
  change 0x8000 + 48 ≤ (x - (0xA0000 - word 0x8000)).toNat
  rw [show (0xA0000 - word 0x8000 : Word) = 0x98000 from rfl, BitVec.toNat_sub]
  simp only [BitVec.reduceToNat]
  omega

/-- The inputs lie above the stack. -/
private theorem places {x : Word} (h : Fixed x) : 0xB0000 ≤ x.toNat ∧ x.toNat < 0x100000 := by
  obtain ⟨r, mem, low, high⟩ := h
  simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only at * <;> omega

/-- The stack area with its inputs. -/
private theorem frame : GoFrame access arena.heap visit.a visit.g Fixed memory memory where
  held := {
    deep := by decide
    write := range (by decide) fun x low _ => by
      change 0x1000 ≤ x.toNat
      have : (visit.a.sp - word visit.a.depth).toNat = 0x98000 := by decide
      omega
    read := range (by decide) fun _ _ _ => trivial
    records := fun x mine => by
      have := below mine
      change 0x8000 + 48 ≤ (x - (0xA0000 - word 0x8000)).toNat
      rw [show (0xA0000 - word 0x8000 : Word) = 0x98000 from rfl, BitVec.toNat_sub]
      simp only [BitVec.reduceToNat]
      omega }
  aligned := by decide
  used := {
    area := range (by decide) fun x low _ => safe low
    whole := fun x low _ => live.mpr (.inr (le_trans (by decide) low)) }
  guard := ⟨by decide, range (by decide) fun _ _ _ => trivial,
    input (0xB0010, 8) (by decide) (by decide) (by decide) (by decide)⟩
  bound := by decide +kernel
  off := fun x mem => off (by have := places mem; omega) (by have := places mem; omega)
  same := fun _ _ => rfl
  safe := fun x mem => safe (by have := places mem; omega)

/-- A range above the stack that holds no input. -/
private theorem owned {o : Word} {n : Nat} (low : 0xB0000 ≤ o.toNat)
    (high : o.toNat + n ≤ 0x100000)
    (gap : ∀ r ∈ inputs, r.1 + r.2 ≤ o.toNat ∨ o.toNat + n ≤ r.1) :
    GoOwned access arena.heap visit.a Fixed o n memory where
  read := range (by omega) fun _ _ _ => trivial
  write := range (by omega) fun x one _ => by change 0x1000 ≤ x.toNat; omega
  safe := range (by omega) fun x one _ => safe (by omega)
  off := range (by omega) fun x one two => off (by omega) (by omega)
  apart := fun x ⟨r, mem, one, two⟩ => by
    have := gap r mem
    have := places ⟨r, mem, one, two⟩
    rw [BitVec.toNat_sub]
    omega

/-- Two ranges with a gap. -/
private theorem split {r q : Word × Nat}
    (one : r.1.toNat + r.2 ≤ q.1.toNat ∨ q.1.toNat + q.2 ≤ r.1.toNat)
    (low : r.1.toNat + r.2 < 2 ^ 64) (high : q.1.toNat + q.2 < 2 ^ 64) : Apart r q := by
  intro x hit other
  simp only [Hits, BitVec.toNat_sub] at hit other
  have := x.isLt
  omega

/-- Readable inputs. -/
private theorem seen {b : Word} {n : Nat} (h : Span Fixed b n) :
    Span (Multisig.Seen access Fixed) b n := h.mono fun _ mem => ⟨trivial, mem⟩

/-- The fixed fields of the engine. -/
private theorem engine : Engine access Fixed job.ctx place memory where
  lined := by decide
  read := range (by decide) fun _ _ _ => trivial
  write := range (by decide) fun x low _ => by
    change 0x1000 ≤ x.toNat
    exact le_trans (by decide) low
  fixed := by
    intro r mem
    simp only [fixedWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact input (0xC0000, 128) (by decide) (by decide) (by decide) (by decide)
    · exact input (0xC0120, 8) (by decide) (by decide) (by decide) (by decide)
    · exact input (0xC0130, 24) (by decide) (by decide) (by decide) (by decide)
    · exact input (0xC0150, 16) (by decide) (by decide) (by decide) (by decide)
    · exact input (0xC01B0, 8) (by decide) (by decide) (by decide) (by decide)
    · exact input (0xC01A0, 8) (by decide) (by decide) (by decide) (by decide)
  flags := by decide +kernel
  main := by decide +kernel
  wide := by decide
  alt := by decide +kernel
  lax := by decide +kernel
  scripts := by decide +kernel
  index := by decide +kernel
  record := ⟨seen (input (0xF0018, 24) (by decide) (by decide) (by decide) (by decide)),
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  size := by decide
  code := ⟨seen (input (0xF0100, 5) (by decide) (by decide) (by decide) (by decide)),
    by decide +kernel⟩
  tap := by decide +kernel

/-- The state of the rule. -/
private theorem holds : Holds access arena.heap visit.a Fixed job.ctx place visit.conds visit.room
    visit.st memory where
  owned := by
    intro r mem
    simp only [cells, openWords, tapWords, job, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact owned (by decide) (by decide) (by decide)
  apart := by
    simp only [cells, openWords, tapWords, job, List.cons_append, List.nil_append,
      List.append_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      exact split (by decide) (by decide) (by decide)
  still := by
    intro r mem
    simp only [stillWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact owned (by decide) (by decide) (by decide)
  clear := by
    intro r mem q other
    simp only [stillWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    simp only [cells, openWords, tapWords, job, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at other
    rcases mem with rfl | rfl | rfl | rfl <;>
      rcases other with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact split (by decide) (by decide) (by decide)
  engine := engine
  stack := by
    refine ⟨[⟨0xF0200, 1, [1]⟩], rfl, by decide +kernel, by decide, ⟨⟨by decide +kernel,
      by decide +kernel, by decide +kernel⟩, trivial⟩, fun x mem => ?_⟩
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨seen (input (0xF0200, 1) (by decide) (by decide) (by decide) (by decide)),
      by decide +kernel, by decide, by decide, by decide⟩
  altStack := ⟨[], rfl, by decide +kernel, by decide, trivial, fun _ no => by cases no⟩
  record := by decide +kernel
  conditions := ⟨by decide, by decide, by decide, by decide +kernel, trivial⟩
  count := by decide +kernel
  separator := by decide +kernel
  tap := trivial

/-- One concrete state meets every assumption at the entry of an opcode. -/
theorem given : Given job visit memory where
  frame := frame
  area := by decide
  holds := holds
  small := .of_small _ (by decide) (by decide)
  data := ⟨⟨by decide, fun _ no => absurd no (Nat.not_lt_zero _)⟩,
    fun _ no => absurd no (Nat.not_lt_zero _), by decide, by decide, by decide⟩
  plain _ := rfl
  next := by decide +kernel
  position := by decide +kernel
  nested := by decide
  parses := by
    unfold Spend.Parses
    decide +kernel
  running := by decide +kernel
  mode := ⟨rfl, .inl (by decide +kernel)⟩
  enabled := by decide
  reached := by decide
  extra := trivial
  rich := by
    change 256 + 0 ≤ 8 * (arena.size - arena.used memory)
    rw [empty]
    decide

end BtcLean.Impl.ISA.Loop.Example
