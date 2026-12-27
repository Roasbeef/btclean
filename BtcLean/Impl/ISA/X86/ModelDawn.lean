import BtcLean.Impl.ISA.LoopScript
import BtcLean.Impl.ISA.X86.LoopCaller
import BtcLean.Impl.ISA.X86.ModelSeat

/-!
  # The entry of btcd's script loop in the example on x86-64

  Execute can start with the input script, or with the output script if the input script is
  empty. This module gives the words that the engine needs for both cases.

  Checked claims:
  * The memory holds the first state of the Script rule.
  * The caller has called Execute, and the loop can start.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend (flagWord)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script (SigVersion SignatureChecker Token)

variable {n cap depth spare fee need : Nat} {script : List UInt8} {flags : Script.Flags}
  {text : Word} {low : Memory} {E : Nat → Word} {H : GoHeap} {f : Flags}

/-- The objects of the loop for the script with the number `n`. -/
def sceneAt (n : Nat) (text : Word) (cap : Nat) : Place where
  vm := spot 0
  main := spot 61
  alt := spot 3070
  table := spot 55
  count := 2
  index := n
  text := text
  cap := cap
  tap := 0

/-- The start of the first script. -/
def dawn (depth spare : Nat) : Turn := ⟨0, .initial [] 0, seat depth, thread, granted, 0, 0, spare⟩

/-- The words of the engine that are zero at the start. -/
def blanks : List Nat := [21, 25, 31, 37, 39, 41, 43, 44, 45, 46, 47, 53, 54]

/-- The words `E` describe an engine before the first opcode of the script with the number
`n`. This script has `cap` bytes at `text`. -/
structure Dawning (E : Nat → Word) (flags : Script.Flags) (n : Nat) (text : Word)
    (cap : Nat) : Prop where
  /-- The flags. -/
  flags : E 0 = flagWord flags
  /-- The list of scripts. -/
  scripts : E 16 = spot 55 ∧ E 17 = 2
  /-- The index of the script. -/
  index : E 19 = word n ∧ n < 2
  /-- The slice of the tokenizer. -/
  token : E 22 = text ∧ E 23 = word cap ∧ E 24 = word cap
  /-- The number of the last opcode is minus one. -/
  position : E 26 = 0xffffffff
  /-- The main stack. -/
  main : E 36 = spot 61 ∧ E 38 = word 1003
  /-- The altstack. -/
  alt : E 40 = spot 3070 ∧ E 42 = word 1000
  /-- The other words. -/
  zero : ∀ k ∈ blanks, E k = 0

private theorem flag_low (flags : Script.Flags) :
    flagWord flags >>> (8 * (0 % 8)) &&& BitVec.ofNat 64 (2 ^ (8 * 4) - 1) = flagWord flags := by
  cases flags
  decide +revert +kernel

/-- The program may read and write the engine. -/
private theorem engine_span :
    Span permissions.readable (spot 0) 440 ∧ Span permissions.writable (spot 0) 440 := by
  have at_ : (spot 0).toNat = 0x4000000 := by decide
  refine ⟨interval (by decide) fun x _ up => ?_, interval (by decide) fun x down up => ?_⟩
  · rw [at_] at up
    exact show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega
  rw [at_] at up down
  exact ⟨show 0x4000000 ≤ x.toNat by omega, show x.toNat < 2 ^ 47 by omega⟩

/-- The fixed words of the engine are inputs. -/
private theorem fixed_granted : ∀ r ∈ fixedWords (spot 0), Span granted r.1 r.2 := by
  intro r mem
  have at_ : (spot 0).toNat = 0x4000000 ∧ (spot 0 + 288).toNat = 0x4000120 ∧
      (spot 0 + 304).toNat = 0x4000130 ∧ (spot 0 + 336).toNat = 0x4000150 ∧
        (spot 0 + 432).toNat = 0x40001b0 ∧ (spot 0 + 416).toNat = 0x40001a0 := by decide
  simp only [fixedWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact interval (by dsimp only; omega) fun x lo hi => .inr (.inr (by dsimp only at lo hi; omega))

/-- The engine of the example is at the start of the script. -/
private theorem engine_ready (d : Dawning E flags n text cap)
    (entry : ScriptAt permissions granted (ground E low) (spot 55) n text cap script)
    (checker : SignatureChecker) :
    Engine permissions granted ⟨flags, .base, checker, script⟩ (sceneAt n text cap)
      (ground E low) where
  lined := (by decide :
    (spot 0).toNat % 8 = 0 ∧ (spot 61).toNat % 8 = 0 ∧ (spot 3070).toNat % 8 = 0)
  read := engine_span.1
  write := engine_span.2
  fixed := fixed_granted
  flags := (congrArg (readLE _ · 4) (BitVec.add_zero _).symm).trans
    (ground_read (o := 0) (w := 4) d.flags (flag_low flags) (by decide) (by decide))
  main := ⟨(ground_word (k := 36) (by decide)).trans d.main.1,
    (ground_word (k := 38) (by decide)).trans d.main.2⟩
  alt := ⟨(ground_word (k := 40) (by decide)).trans d.alt.1,
    (ground_word (k := 42) (by decide)).trans d.alt.2⟩
  wide := ⟨le_rfl, by change 1003 + 1000 < 2 ^ 31; decide⟩
  lax := ⟨ground_read (o := 312) (w := 1) (d.zero 39 (by decide)) (by decide) (by decide)
      (by decide),
    ground_read (o := 344) (w := 1) (d.zero 43 (by decide)) (by decide) (by decide) (by decide)⟩
  scripts := ⟨(ground_word (k := 16) (by decide)).trans d.scripts.1,
    (ground_word (k := 17) (by decide)).trans d.scripts.2⟩
  index := ⟨(ground_word (k := 19) (by decide)).trans d.index.1, d.index.2⟩
  record := entry.record
  size := entry.size
  code := entry.code
  tap := (ground_word (k := 53) (by decide)).trans (d.zero 53 (by decide))

/-- A word of the engine that is zero. -/
private theorem nil (d : Dawning E flags n text cap) (k : Nat) (mem : k ∈ blanks)
    (few : k < 61) : readLE (ground E low) (spot 0 + word (8 * k)) 8 = 0 :=
  (ground_word few).trans (d.zero k mem)

/-- The memory of the example holds the first state of the rule. -/
private theorem holds_first (d : Dawning E flags n text cap)
    (entry : ScriptAt permissions granted (ground E low) (spot 55) n text cap script)
    (checker : SignatureChecker) (small : depth ≤ 2 ^ 40) (view : Carried H depth (ground E low)) :
    Loop.Holds permissions H (seat depth) granted ⟨flags, .base, checker, script⟩
      (sceneAt n text cap) 0 0 (.initial [] 0) (ground E low) where
  owned := by
    intro r mem
    refine view.owned _ _ ?_
    change r ∈ cells (sceneAt 0 0 0) 0 0 .base at mem
    simp only [cells, openWords, tapWords, List.cons_append, List.nil_append, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact seat_none
      | exact seat_owned small (by decide) (by decide) (by decide)
  apart := by
    change (cells (sceneAt 0 0 0) 0 0 .base).Pairwise BtcLean.Impl.ISA.Apart
    simp only [cells, openWords, tapWords, List.cons_append, List.nil_append, List.append_nil,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, false_imp_iff, implies_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      exact seat_split (by decide) (by decide) (by decide)
  still := by
    intro r mem
    refine view.owned _ _ ?_
    change r ∈ stillWords (spot 0) at mem
    simp only [stillWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;>
      exact seat_owned small (by decide) (by decide) (by decide)
  clear := by
    intro r one q two
    change r ∈ stillWords (spot 0) at one
    change q ∈ cells (sceneAt 0 0 0) 0 0 .base at two
    simp only [stillWords, List.mem_cons, List.not_mem_nil, or_false] at one
    simp only [cells, openWords, tapWords, List.cons_append, List.nil_append, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at two
    rcases one with rfl | rfl | rfl | rfl <;>
      rcases two with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact seat_split (by decide) (by decide) (by decide)
  engine := engine_ready d entry checker
  stack := ⟨[], rfl, nil d 37 (by decide) (by decide), Nat.zero_le _, trivial, by simp⟩
  altStack := ⟨[], rfl, nil d 41 (by decide) (by decide), by decide, trivial, by simp⟩
  record := ⟨nil d 44 (by decide) (by decide), nil d 45 (by decide) (by decide),
    nil d 46 (by decide) (by decide)⟩
  conditions := ⟨by decide, le_rfl, by decide, trivial⟩
  count := ⟨nil d 47 (by decide) (by decide), by decide⟩
  separator := ⟨nil d 21 (by decide) (by decide), Nat.zero_le _⟩
  tap := trivial

/-- The caller has called Execute, and the loop can start. The theorem holds for any further
facts `extra` about the inputs. -/
theorem entered {extra : (Word → Prop) → Memory → Prop}
    {steady : ∀ (I J : Word → Prop) (m heap : Memory), extra I m →
      (∀ x, I x → J x ∧ heap x = m x) → extra J heap}
    (d : Dawning E flags n text script.length)
    (guard : readLE low (thread + 16) 8 = stackLimit)
    (entry : ScriptAt permissions granted (ground E low) (spot 55) n text script.length script)
    (checker : SignatureChecker) (parses : Spend.Parses script)
    (mode : ∀ t ∈ Token.readAll script,
      Mode (ground E low) (sceneAt n text script.length) t.opcode .base)
    (deep : need + 256 ≤ depth) (small : depth ≤ 2 ^ 40) (view : Carried H depth (ground E low))
    (rich : script.length * fee + spare ≤ H.room (ground E low))
    (facts : extra granted (ground E low)) :
    Called ⟨permissions, H, ⟨flags, .base, checker, script⟩, sceneAt n text script.length, extra,
      steady, fee, need, 0, 0⟩ (dawn depth spare) 0x400000 (executing f (ground E low)) where
  run := ⟨rfl, rfl, rfl, rfl, rfl⟩
  back := ground_back
  canonical := by decide
  self := rfl
  callback := nil d 54 (by decide) (by decide)
  ready := {
    frame := view.frame (seat_frame guard small)
    area := ⟨deep, (by decide : 16 ≤ 152)⟩
    holds := holds_first d entry checker small view
    small := Nat.zero_le _
    token := ⟨⟨(ground_word (k := 22) (by decide)).trans d.token.1,
      (ground_word (k := 23) (by decide)).trans d.token.2.1,
      (ground_word (k := 24) (by decide)).trans d.token.2.2,
      ground_read (o := 204) (w := 4) (r := 0) (d.zero 25 (by decide)) (by decide) (by decide)
        (by decide),
      nil d 31 (by decide) (by decide)⟩, Nat.zero_le _⟩
    position := by
      refine ⟨?_, le_rfl⟩
      have := ground_read (low := low) (o := 208) (w := 4) (r := 0xffffffff) d.position (by decide)
        (by decide) (by decide)
      refine (congrArg (fun v : Word => v.truncate 32 + 1) this).trans
        (by decide : (0xffffffff : Word).truncate 32 + 1 = BitVec.ofNat 32 0)
    nested := le_rfl
    parsed := parses
    parses := parses
    reaches := ⟨[], rfl⟩
    mode := mode
    extra := facts
    enough := by
      rw [Job.hoard_other (by change SigVersion.base ≠ _; decide), Nat.add_zero]
      exact rich }

end BtcLean.Impl.ISA.X86.Model
