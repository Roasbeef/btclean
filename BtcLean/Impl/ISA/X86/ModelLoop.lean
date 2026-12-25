import BtcLean.Impl.ISA.X86.LoopCaller
import BtcLean.Impl.ISA.X86.LoopSpendJob
import BtcLean.Impl.ISA.X86.ModelHash

/-!
  # The example memory at the entry of btcd's script loop on x86-64

  The theorems about the loop assume many facts about one memory. The memory of
  the example holds a transaction, two scripts and an engine for them, as the
  caller of Execute sees them.

  Checked claims:
  * This memory has every fact about the stack, the engine, the transaction and
    the scripts that the loop needs, with and without the P2SH mark.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend (flagWord)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script (SignatureChecker SpendContext)

variable {body : TxBody} {i n depth spare fee need : Nat} {input : TxIn} {sig pk : List UInt8}
  {flags : Script.Flags} {a x : Word} {m : Memory} {mark : Bool} {f : Flags} {H : GoHeap}
  {ctx : SpendContext}

/-- The inputs of the loop: the inputs of Execute and the words of the engine
that never change. -/
def granted (x : Word) : Prop :=
  issued x ∨ 0x4000000 ≤ x.toNat ∧ x.toNat < 0x4000080 ∨
    0x4000120 ≤ x.toNat ∧ x.toNat < 0x4000128 ∨ 0x4000130 ≤ x.toNat ∧ x.toNat < 0x4000148 ∨
      0x4000150 ≤ x.toNat ∧ x.toNat < 0x4000160 ∨ 0x40001b0 ≤ x.toNat ∧ x.toNat < 0x40001b8

/-- The stack area of the loop. -/
def seat (depth : Nat) : StackArea := ⟨old + 144, depth, 152⟩

/-- The objects of the loop. -/
def scenery (size : Nat) : Place where
  vm := spot 0
  main := spot 61
  alt := spot 3070
  table := spot 55
  count := 2
  index := 0
  text := 0xc000
  cap := size
  tap := 0

/-- The two scripts. -/
def pair (sig pk : List UInt8) : Scripts := fun i =>
  if i = 0 then (sig, 0xc000, sig.length) else (pk, 0x9000, pk.length)

/-- The start of the input script. -/
def dawn (depth spare : Nat) : Turn := ⟨0, .initial [] 0, seat depth, thread, granted, 0, 0, spare⟩

private theorem granted_place (h : granted x) :
    x.toNat < 0x4000000 + 8 * 6070 ∧ ¬arena.Record x := by
  rcases h with old' | h
  · exact ⟨issued_low old', issued_free old'⟩
  exact ⟨by omega, fun mine => by have := records mine; omega⟩

private theorem seat_nat (small : depth ≤ 2 ^ 40) :
    (old + 144 - word depth).toNat = 0x600000000090 - depth := by
  rw [BitVec.toNat_sub, show (old + 144).toNat = 0x600000000090 from by decide, word,
    BitVec.toNat_ofNat]
  omega

/-- An address in the used part of the arena, or below it, is not in the stack area. -/
theorem seat_off (small : depth ≤ 2 ^ 40) (low : x.toNat < 0x4000000 + 8 * 6070) :
    (seat depth).Off x := by
  change depth + 152 ≤ (x - (old + 144 - word depth)).toNat
  rw [BitVec.toNat_sub, seat_nat small]
  omega

/-- What the runtime leaves alone while four objects are in use. -/
theorem seat_safe (used : 6070 ≤ arena.used m) (free : ¬arena.Record x)
    (place : x.toNat < 0x4000000 + 8 * 6070 ∨ 0x600000000090 ≤ x.toNat) :
    arena.heap.Safe (old + 144) m x := by
  refine ⟨?_, free, ?_⟩
  · change x.toNat < 0x4000000 + 8 * arena.used m ∨ 0x4000000 + 8 * 2 ^ 42 ≤ x.toNat
    omega
  change x.toNat < 2 ^ 46 ∨ (old + 144).toNat ≤ x.toNat
  rw [show (old + 144).toNat = 0x600000000090 from by decide]
  omega

/-- The stack area is free. -/
theorem seat_held (small : depth ≤ 2 ^ 40) :
    StackArea.Held permissions arena.heap (seat depth) := by
  have at_ := seat_nat small
  refine ⟨?_, interval ?_ fun x lo hi => ?_, interval ?_ fun x lo hi => ?_, fun x mine => ?_⟩
  · change 2 ^ 46 + depth ≤ (old + 144).toNat
    rw [show (old + 144).toNat = 0x600000000090 from by decide]
    omega
  · change (old + 144 - word depth).toNat + (depth + 152) ≤ _
    omega
  · change (old + 144 - word depth).toNat ≤ _ at lo
    change _ < (old + 144 - word depth).toNat + (depth + 152) at hi
    rw [at_] at lo hi
    exact ⟨by omega, by omega⟩
  · change (old + 144 - word depth).toNat + (depth + 152) ≤ _
    omega
  · change (old + 144 - word depth).toNat ≤ _ at lo
    change _ < (old + 144 - word depth).toNat + (depth + 152) at hi
    rw [at_] at lo hi
    change x.toNat < 2 ^ 47
    omega
  have := records mine
  exact seat_off small (by omega)

/-- The stack area, the goroutine and the inputs of the loop. -/
theorem seat_frame (l : Fits body i input sig pk) (small : depth ≤ 2 ^ 40) :
    GoFrame permissions arena.heap (seat depth) thread granted
      (board mark body i input sig pk flags) (board mark body i input sig pk flags) where
  held := seat_held small
  aligned := (by decide : (old + 144).toNat % 8 = 0)
  used := by
    refine ⟨interval (show (old + 144).toNat + 152 ≤ 2 ^ 64 by decide) fun x lo hi =>
      seat_safe board_used.ge (fun mine => ?_) (.inr lo), fun x lo _ => .inr ?_⟩
    · have := records mine
      have high : 0x600000000090 ≤ x.toNat := lo
      omega
    change 2 ^ 46 ≤ x.toNat at lo
    change 0x4000000 + 8 * 2 ^ 42 ≤ x.toNat
    omega
  guard := ⟨by decide, interval (by decide) fun x _ hi =>
      hi.trans (show (thread + 16).toNat + 8 < 2 ^ 47 by decide),
    guard_held.mono fun _ h => .inl (issued_lasting h)⟩
  bound := by
    rw [(Spend.TxRead.Spans.keep (fun _ h => board_same h) guard_held).trans
      (word_loaded l (v := 0) (field_mem (by simp [fields])))]
    change 0 + depth ≤ (old + 144).toNat
    rw [show (old + 144).toNat = 0x600000000090 from by decide]
    omega
  off x mem := seat_off small (granted_place mem).1
  same _ _ := rfl
  safe x mem := seat_safe board_used.ge (granted_place mem).2 (.inl (granted_place mem).1)

/-- An object of the engine that holds no input. -/
theorem seat_owned (small : depth ≤ 2 ^ 40) (low : 0x4000000 ≤ a.toNat)
    (high : a.toNat + n ≤ 0x4000000 + 8 * 6070)
    (free : 0x4000080 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000120 ∨
      0x4000128 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000130 ∨
        0x4000148 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000150 ∨
          0x4000160 ≤ a.toNat ∧ a.toNat + n ≤ 0x40001b0 ∨ 0x40001e8 ≤ a.toNat) :
    GoOwned permissions arena.heap (seat depth) granted a n
      (board mark body i input sig pk flags) where
  read := interval (by omega) fun x _ up => show x.toNat < 2 ^ 47 by omega
  write := interval (by omega) fun x down up =>
    ⟨show 0x4000000 ≤ x.toNat by omega, show x.toNat < 2 ^ 47 by omega⟩
  safe := interval (by omega) fun x down up => seat_safe board_used.ge (fun mine => by
    have := records mine
    omega) (.inl (by omega))
  off := interval (by omega) fun x _ up => seat_off small (by omega)
  apart x mine := by
    unfold granted issued at mine
    rw [BitVec.toNat_sub]
    omega

/-- An array without elements holds no input. -/
private theorem none_owned :
    GoOwned permissions arena.heap (seat depth) granted 0 0
      (board mark body i input sig pk flags) where
  read := interval (by decide) fun x _ up => absurd up (by simp)
  write := interval (by decide) fun x _ up => absurd up (by simp)
  safe := interval (by decide) fun x _ up => absurd up (by simp)
  off := interval (by decide) fun x _ up => absurd up (by simp)
  apart _ _ := Nat.zero_le _

/-- A range of inputs of the loop. -/
private theorem reach (fits : a.toNat + n ≤ 0x4000000 + 8 * 6070)
    (all : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → granted x) :
    Span (Multisig.Seen permissions granted) a n :=
  interval (by omega) fun x lo hi => ⟨show x.toNat < 2 ^ 47 by omega, all x lo hi⟩

/-- Two ranges with a gap. -/
private theorem split {r q : Word × Nat}
    (one : r.1.toNat + r.2 ≤ q.1.toNat ∨ q.1.toNat + q.2 ≤ r.1.toNat)
    (low : r.1.toNat + r.2 < 2 ^ 64) (high : q.1.toNat + q.2 < 2 ^ 64) :
    BtcLean.Impl.ISA.Apart r q := by
  intro x hit other
  simp only [Hits, BitVec.toNat_sub] at hit other
  have := x.isLt
  omega

/-- A part of an engine word that does not depend on the example. -/
private theorem fixed_part (v : Word) (o w : Nat) (r : Word)
    (at_ : engineWord mark (start body i input sig pk) flags i sig.length pk.length (o / 8) = v)
    (value : v >>> (8 * (o % 8)) &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1) = r)
    (few : o + w ≤ 488) (one : o % 8 + w ≤ 8) :
    readLE (board mark body i input sig pk flags) (spot 0 + word o) w = r := by
  rw [board_part few one, at_, value]

/-- The scripts of the example are in the list of the engine. -/
theorem listed (l : Fits body i input sig pk) (k : Nat) (lt : k < 2) :
    ScriptAt permissions granted (board mark body i input sig pk flags) (spot 55) k
      (pair sig pk k).2.1 (pair sig pk k).2.2 (pair sig pk k).1 := by
  have one := l.sigSmall
  have two := l.pkSmall
  have text {a : Word} {bytes : List UInt8} (low : a.toNat + bytes.length ≤ 0xf000)
      (contents : ∀ j (hj : j < bytes.length), Spend.TxFixture.memory body i input sig pk segments
        (a + word j) = bytes[j].toBitVec) :
      Span (Multisig.Seen permissions granted) a bytes.length ∧
        ∀ j (hj : j < bytes.length),
          board mark body i input sig pk flags (a + word j) = bytes[j].toBitVec := by
    have held : Low a bytes.length := .inl (by omega)
    refine ⟨held.held.mono fun _ h => ⟨h.1, .inl (issued_lasting h.2)⟩, fun j lt => ?_⟩
    refine (board_same (held.held.2 j lt).2).trans (Eq.trans (ite_eq_left ?_) (contents j lt))
    change (a + word j).toNat < 0x4000000
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have record (k : Nat) (lt : k < 2) :
      Span (Multisig.Seen permissions granted) (spot 55 + word (24 * k)) 24 := by
    have at_ : (spot 55 + word (24 * k)).toNat = 0x40001b8 + 24 * k := by
      rw [BitVec.toNat_add, spot_nat (by decide), word, BitVec.toNat_ofNat]
      omega
    exact reach (by omega) fun x lo hi => .inl (.inr (by omega))
  have cases' : k = 0 ∨ k = 1 := by omega
  rcases cases' with rfl | rfl
  · exact {
      lined := by decide
      record := ⟨record 0 lt, board_word (k := 55) (by decide), board_word (k := 56) (by decide),
        board_word (k := 57) (by decide)⟩
      size := ⟨le_rfl, by change sig.length < _; omega, by change sig.length < _; omega⟩
      code := text (a := 0xc000) (bytes := sig) (by change 0xc000 + _ ≤ _; omega)
        (Spend.SplitFixture.unlockingWith l.front) }
  exact {
    lined := by decide
    record := ⟨record 1 lt, board_word (k := 58) (by decide), board_word (k := 59) (by decide),
      board_word (k := 60) (by decide)⟩
    size := ⟨le_rfl, by change pk.length < _; omega, by change pk.length < _; omega⟩
    code := text (a := 0x9000) (bytes := pk) (by change 0x9000 + _ ≤ _; omega)
      (Spend.SplitFixture.lockingWith l.front) }

/-- The engine of the example holds the transaction. -/
theorem spending (l : Fits ctx.tx.body i input sig pk) (index : ctx.index = i) :
    SpendGiven permissions ctx (spot 0) granted (board mark ctx.tx.body i input sig pk flags)
      (bif mark then 1 else 0) := by
  obtain ⟨spans, sized, lined, same⟩ := transaction (mark := mark) (flags := flags) l
  exact {
    tx := RV64.Legacy.spans_mono (fun x h => ⟨h.1, h.2.elim .inl fun near => .inr (.inl (by
      have at_ : (spot 0 + 8).toNat = 0x4000008 := by decide
      rw [BitVec.toNat_sub, at_] at near
      have := x.isLt
      omega))⟩) spans
    lined := lined
    sized := sized
    body := same.symm
    own := reach (by decide) fun x lo hi => .inr (.inl (by
      have at_ : (spot 0 + 72).toNat = 0x4000048 := by decide
      omega))
    index := ⟨(board_word (k := 9) (by decide)).trans (by rw [index]; rfl), by
      have few : ctx.index < ctx.tx.body.inputs.val.length := index ▸ l.complete.valid
      rw [← same, Spend.TxRead.body_inputs] at few
      exact few⟩
    version := fixed_part (bif mark then 0x10000 else 0) 80 2 0 rfl (by cases mark <;> decide)
      (by decide) (by decide)
    mark := fixed_part (bif mark then 0x10000 else 0) 82 1 _ rfl (by cases mark <;> decide)
      (by decide) (by decide)
    cache := board_word (k := 11) (by decide) }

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
    exact show x.toNat < 2 ^ 47 by omega
  rw [at_] at up down
  exact ⟨show 0x4000000 ≤ x.toNat by omega, show x.toNat < 2 ^ 47 by omega⟩

/-- The fixed words of the engine are inputs. -/
private theorem fixed_granted : ∀ r ∈ fixedWords (spot 0), Span granted r.1 r.2 := by
  intro r mem
  have at_ : (spot 0).toNat = 0x4000000 ∧ (spot 0 + 288).toNat = 0x4000120 ∧
      (spot 0 + 304).toNat = 0x4000130 ∧ (spot 0 + 336).toNat = 0x4000150 ∧
        (spot 0 + 432).toNat = 0x40001b0 := by decide
  simp only [fixedWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;>
    exact interval (by dsimp only; omega) fun x lo hi => .inr (by dsimp only at lo hi; omega)

/-- The engine of the example is at the start of the input script. -/
private theorem engine_ready (l : Fits body i input sig pk) (checker : SignatureChecker) :
    Engine permissions granted ⟨flags, .base, checker, sig⟩ (scenery sig.length)
      (board mark body i input sig pk flags) := by
  have first := listed (mark := mark) (flags := flags) l 0 (by decide)
  exact {
    lined := (by decide :
      (spot 0).toNat % 8 = 0 ∧ (spot 61).toNat % 8 = 0 ∧ (spot 3070).toNat % 8 = 0)
    read := engine_span.1
    write := engine_span.2
    fixed := fixed_granted
    flags := (congrArg (readLE _ · 4) (BitVec.add_zero _).symm).trans
      (fixed_part (flagWord flags) 0 4 _ rfl (flag_low flags) (by decide) (by decide))
    main := ⟨board_word (k := 36) (by decide), board_word (k := 38) (by decide)⟩
    alt := ⟨board_word (k := 40) (by decide), board_word (k := 42) (by decide)⟩
    lax := ⟨fixed_part 0 312 1 0 rfl (by decide) (by decide) (by decide),
      fixed_part 0 344 1 0 rfl (by decide) (by decide) (by decide)⟩
    scripts := ⟨board_word (k := 16) (by decide), board_word (k := 17) (by decide)⟩
    index := ⟨board_word (k := 19) (by decide), (by decide : 0 < 2)⟩
    record := first.record
    size := first.size
    code := first.code
    tap := board_word (k := 53) (by decide) }

/-- What carries the facts about the arena over to another view of the heap. -/
structure Carried (H : GoHeap) (depth : Nat) (m : Memory) : Prop where
  /-- The frame of the loop. -/
  frame : GoFrame permissions arena.heap (seat depth) thread granted m m →
    GoFrame permissions H (seat depth) thread granted m m
  /-- The objects of the engine. -/
  owned : ∀ a n, GoOwned permissions arena.heap (seat depth) granted a n m →
    GoOwned permissions H (seat depth) granted a n m

/-- The memory of the example holds the first state of the rule. -/
private theorem holds_first (l : Fits body i input sig pk) (checker : SignatureChecker)
    (small : depth ≤ 2 ^ 40) (view : Carried H depth (board mark body i input sig pk flags)) :
    Loop.Holds permissions H (seat depth) granted ⟨flags, .base, checker, sig⟩
      (scenery sig.length) 0 0 (.initial [] 0) (board mark body i input sig pk flags) where
  owned := by
    intro r mem
    refine view.owned _ _ ?_
    change r ∈ cells (scenery 0) 0 0 .base at mem
    simp only [cells, openWords, tapWords, List.cons_append, List.nil_append, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact none_owned
      | exact seat_owned small (by decide) (by decide) (by decide)
  apart := by
    change (cells (scenery 0) 0 0 .base).Pairwise BtcLean.Impl.ISA.Apart
    simp only [cells, openWords, tapWords, List.cons_append, List.nil_append, List.append_nil,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, false_imp_iff, implies_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      exact split (by decide) (by decide) (by decide)
  still := by
    intro r mem
    refine view.owned _ _ ?_
    change r ∈ stillWords (spot 0) at mem
    simp only [stillWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;>
      exact seat_owned small (by decide) (by decide) (by decide)
  clear := by
    intro r one q two
    change r ∈ stillWords (spot 0) at one
    change q ∈ cells (scenery 0) 0 0 .base at two
    simp only [stillWords, List.mem_cons, List.not_mem_nil, or_false] at one
    simp only [cells, openWords, tapWords, List.cons_append, List.nil_append, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at two
    rcases one with rfl | rfl | rfl <;>
      rcases two with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact split (by decide) (by decide) (by decide)
  engine := engine_ready l checker
  stack := ⟨[], rfl, board_word (k := 37) (by decide), by decide, trivial, by simp⟩
  altStack := ⟨[], rfl, board_word (k := 41) (by decide), by decide, trivial, by simp⟩
  record := ⟨board_word (k := 44) (by decide), board_word (k := 45) (by decide),
    board_word (k := 46) (by decide)⟩
  conditions := ⟨by decide, le_rfl, by decide, trivial⟩
  count := ⟨board_word (k := 47) (by decide), by decide⟩
  separator := ⟨board_word (k := 21) (by decide), Nat.zero_le _⟩
  tap := trivial

/-- The caller of the example has called Execute, and the loop can start. The
theorem holds for any further facts `extra` about the inputs. -/
theorem dawned {extra : (Word → Prop) → Memory → Prop}
    {steady : ∀ (I J : Word → Prop) (m heap : Memory), extra I m →
      (∀ x, I x → J x ∧ heap x = m x) → extra J heap}
    (l : Fits body i input sig pk) (checker : SignatureChecker) (parses : Spend.Parses sig)
    (deep : need + 256 ≤ depth) (small : depth ≤ 2 ^ 40)
    (view : Carried H depth (board mark body i input sig pk flags))
    (rich : sig.length * fee + spare ≤ H.room (board mark body i input sig pk flags))
    (facts : extra granted (board mark body i input sig pk flags)) :
    Called ⟨permissions, H, ⟨flags, .base, checker, sig⟩, scenery sig.length, extra, steady, fee,
      need⟩ (dawn depth spare) 0x400000 (arriving mark body i input sig pk flags f) where
  run := ⟨rfl, rfl, rfl, rfl, rfl⟩
  back := board_back
  canonical := by decide
  self := rfl
  callback := board_word (k := 54) (by decide)
  ready := {
    frame := view.frame (seat_frame l small)
    area := ⟨deep, (by decide : 16 ≤ 152)⟩
    holds := holds_first l checker small view
    small := Nat.zero_le _
    token := ⟨⟨board_word (k := 22) (by decide), board_word (k := 23) (by decide),
      board_word (k := 24) (by decide),
      fixed_part 0 204 4 0 rfl (by decide) (by decide) (by decide),
      board_word (k := 31) (by decide)⟩, Nat.zero_le _⟩
    position := by
      refine ⟨?_, le_rfl⟩
      have := fixed_part (mark := mark) (body := body) (i := i) (input := input) (sig := sig)
        (pk := pk) (flags := flags) 0xffffffff 208 4 0xffffffff rfl (by decide) (by decide)
        (by decide)
      refine (congrArg (fun v : Word => v.truncate 32 + 1) this).trans
        (by decide : (0xffffffff : Word).truncate 32 + 1 = BitVec.ofNat 32 0)
    nested := le_rfl
    parsed := parses
    parses := parses
    reaches := ⟨[], rfl⟩
    mode := fun _ _ => ⟨rfl, .inl (board_word (k := 49) (by decide))⟩
    extra := facts
    enough := rich }

end BtcLean.Impl.ISA.X86.Model
