import BtcLean.Impl.ISA.X86.ErrorRuntime
import BtcLean.Impl.ISA.X86.ModelReplies
import BtcLean.Impl.ISA.X86.NextBoxAccess

/-!
  # The example runtime and the message of an incomplete push

  For an incomplete push btcd joins four strings and then copies an error value. Its proofs ask
  the runtime for both replies in every state that the program can reach. The replies here do not
  depend on the state of the arena, so they are right for any memory.

  Checked claims:
  * The runtime joins the strings of every message and boxes every error with such a message.
  * It leaves all memory below the arena alone, except for its records, and the stack.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.X86.Services (joinAt next ret skip)

variable {s start : State} {protect : Word → Prop} {parts : List (Word × Word)} {m : Memory}
  {x : Word} {n : Nat}

/-- A byte below the arena that is no record, or a byte of the stack bound, of the stack or above
it. -/
def Fixed (x : Word) : Prop :=
  (x.toNat < 0x4000000 ∨ 0x790000001000 ≤ x.toNat ∧ x.toNat < 0x790000001010 ∨
    0x79fffffffff8 ≤ x.toNat) ∧ ¬arena.Record x

/-- The next free word lies in the arena or just behind it. -/
theorem top_range (m : Memory) :
    0x4000000 ≤ (arena.top m).toNat ∧ (arena.top m).toNat ≤ 0x790000000000 := by
  have few : arena.used m ≤ 0xf1fff800000 := Nat.min_le_left _ _
  have eq : (arena.top m).toNat = (0x4000000 + 8 * arena.used m) % 2 ^ 64 := by
    rw [GoBump.top, word, BitVec.toNat_ofNat]
    rfl
  omega

/-- An allocation changes nothing outside the arena and the records. -/
theorem take_same (few : n ≤ 344) (free : ¬arena.Record x)
    (place : x.toNat < 0x4000000 ∨ 0x790000001000 ≤ x.toNat) {f : Nat → BitVec 8} :
    arena.take m n f x = m x := by
  have := top_range m
  have := x.isLt
  have off : ¬(x - arena.top m).toNat < n := by
    rw [BitVec.toNat_sub]
    omega
  rw [GoBump.take, ite_eq_right off]
  exact GoBump.settle_off free

/-- The length of a message. -/
theorem message_length : (message m parts).length = messageSize parts := by
  induction parts with
  | nil => rfl
  | cons part rest ih =>
    rw [message, List.flatMap_cons, List.length_append]
    rw [message] at ih
    rw [ih, messageSize, messageSize, List.map_cons, List.sum_cons, stringBytes, List.length_ofFn]

private theorem join_reply (at_ : s.pc = btcdAMD64ConcatString4Base) :
    next arena s = ret s joinAt (word (message s.mem (Next.strings s.regs)).length) 0 fun x =>
      if (x - joinAt).toNat < (message s.mem (Next.strings s.regs)).length then
        (message s.mem (Next.strings s.regs)).getD (x - joinAt).toNat 0 else s.mem x := by
  unfold next
  dsimp only
  rw [at_]
  iterate 17 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl]
  rfl

private theorem joinAt_nat : joinAt.toNat = 0x798000000000 := rfl

private theorem join_place (few : n ≤ 79) (lt : x.toNat < 0x798000000000 + n)
    (low : 0x798000000000 ≤ x.toNat) : ¬Fixed x ∧ ¬arena.Record x := by
  refine ⟨fun fixed => ?_, fun mine => ?_⟩
  · have := fixed.1
    omega
  · have := records mine
    omega

/-- The runtime answers both requests for the error of an incomplete push, from any state. -/
theorem message_runtime (fixed : ∀ x, protect x → Fixed x) (sp bp g fs : Word) :
    Next.ErrorRuntime respond protect (Next.ErrorReadable permissions) start sp bp g fs := by
  intro s _ stack _ _ _ _ _ why
  constructor
  · intro pc _ _ _ input
    obtain ⟨-, -, few⟩ := input
    have size := message_length (m := s.mem) (parts := Next.strings s.regs)
    have length : (word (message s.mem (Next.strings s.regs)).length).toNat =
        messageSize (Next.strings s.regs) := by
      rw [size, word, BitVec.toNat_ofNat]
      omega
    have buffer : Span (fun x => Next.ErrorReadable permissions x ∧ ¬protect x) joinAt
        (messageSize (Next.strings s.regs)) := by
      refine interval (by rw [joinAt_nat]; omega) fun x lo hi => ?_
      rw [joinAt_nat] at lo hi
      refine ⟨⟨by omega, ?_⟩, fun mine => (join_place few hi lo).1 (fixed x mine)⟩
      change 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47
      omega
    refine ⟨_, rfl, ?_⟩
    rw [join_reply pc]
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x mine => ?_⟩, ?_, length, ?_⟩
    · have := (fixed x mine).1
      have := x.isLt
      refine ite_eq_right fun lt => ?_
      rw [size, BitVec.toNat_sub, joinAt_nat] at lt
      omega
    · change Storage protect _ joinAt (word _).toNat
      rw [length]
      exact ⟨by decide, buffer.mono fun _ h => h.1, buffer.mono fun _ h => h.2⟩
    · change stringBytes _ joinAt (word _).toNat = _
      rw [length, ← size]
      refine List.ext_getElem (by rw [stringBytes, List.length_ofFn]) fun j lt lt' => ?_
      have back : (joinAt + word j - joinAt).toNat = j := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
        omega
      simp only [stringBytes, List.getElem_ofFn]
      change (if (joinAt + word j - joinAt).toNat < _ then _ else _) = _
      rw [back, ite_eq_left lt', List.getD_eq_getElem _ _ lt']
  · intro pc _ _ _ src _ ptr len _ made value
    obtain ⟨c, d, at_, ⟨-, -, few⟩, reply, rfl, rfl⟩ := made
    obtain rfl := Option.some.inj reply
    have length : ((next arena c).regs 3).toNat = messageSize (Next.strings c.regs) := by
      rw [join_reply at_]
      change (word (message c.mem (Next.strings c.regs)).length).toNat = _
      rw [message_length, word, BitVec.toNat_ofNat]
      omega
    have buffer : (next arena c).regs 0 = joinAt := by
      rw [join_reply at_]
      rfl
    rw [buffer] at value ⊢
    have small := skip_small (arena.top s.mem) (s.regs 4)
    have range := top_range s.mem
    have aligned : (arena.top s.mem).toNat % 8 = 0 := by
      rw [GoBump.top, word, BitVec.toNat_ofNat]
      change (0x4000000 + 8 * _) % 2 ^ 64 % 8 = 0
      omega
    generalize free_eq : skip (arena.top s.mem) (s.regs 4) = free at small
    have spare : free % 8 = 0 := by
      rw [← free_eq]
      unfold skip
      split <;> rfl
    have place : (arena.top s.mem + word free).toNat = (arena.top s.mem).toNat + free := by
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega
    have object : Span (fun x => Next.ErrorReadable permissions x ∧ ¬protect x)
        (arena.top s.mem + word free) 24 := by
      refine interval (by omega) fun x lo hi => ⟨⟨by omega, ?_⟩, fun mine => ?_⟩
      · change 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47
        omega
      · have := (fixed x mine).1
        omega
    have copy (j : Nat) (lt : j < 24) : (arena.take s.mem (free + 24) fun i =>
        s.mem (s.regs 3 + word (i - free))) (arena.top s.mem + word free + word j) =
          s.mem (s.regs 3 + word j) := by
      have back : (arena.top s.mem + word free + word j - arena.top s.mem).toNat = free + j := by
        rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, word, word,
          ← BitVec.ofNat_add, BitVec.toNat_ofNat]
        omega
      rw [GoBump.take, back, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    refine ⟨_, rfl, ?_⟩
    rw [box_reply pc, free_eq]
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x mine => ?_⟩,
      ⟨fun zero => ?_, object.mono fun _ h => h.1, object.mono fun _ h => h.2⟩, ?_, ?_, ?_, ?_⟩
    · have place := (fixed x mine).1
      exact take_same (m := s.mem) (f := fun i => s.mem (s.regs 3 + word (i - free))) small
        (fixed x mine).2 (by omega)
    · have := congrArg BitVec.toNat zero
      change (arena.top s.mem + word free).toNat = 0 at this
      omega
    · change (arena.top s.mem + word free).toNat % 8 = 0
      omega
    · change DisjointRead (arena.top s.mem + word free) 24 joinAt _
      rw [length]
      exact apart (by omega) (by rw [joinAt_nat]; omega) (.inl (by rw [joinAt_nat]; omega))
    · have part (off : Nat) (fits : off + 8 ≤ 24) := Services.copied (off := off) copy fits
      obtain ⟨one, two, three⟩ := value
      refine ⟨?_, (part 8 (by decide)).trans two, (part 16 (by decide)).trans three⟩
      have := part 0 (by decide)
      rw [show word 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero] at this
      exact this.trans one
    · unfold stringBytes
      congr 1
      funext j
      have at_ : (joinAt + word j.val).toNat = 0x798000000000 + j.val := by
        have := j.isLt.trans_eq length
        rw [BitVec.toNat_add, joinAt_nat, word, BitVec.toNat_ofNat]
        omega
      have lt := j.isLt.trans_eq length
      exact take_same (m := s.mem) (f := fun i => s.mem (s.regs 3 + word (i - free)))
        (x := joinAt + word j.val) small (join_place (n := 79) le_rfl (by omega) (by omega)).2
        (.inr (by omega))

/-- The runtime boxes an error value from any state. -/
theorem box_anywhere (fixed : ∀ x, protect x → Fixed x) :
    NewEngine.Runtime permissions respond protect start := by
  intro s _ at_ _ _ _ link _ _
  have small := skip_small (arena.top s.mem) (s.regs 4)
  have range := top_range s.mem
  have user : (s.regs 4).toNat < 2 ^ 47 := by simpa using (link.2 0 (by decide)).1
  have away := skip_apart (top := arena.top s.mem) (by omega) user
  have aligned : (arena.top s.mem).toNat % 8 = 0 := by
    rw [GoBump.top, word, BitVec.toNat_ofNat]
    change (0x4000000 + 8 * _) % 2 ^ 64 % 8 = 0
    omega
  generalize free_eq : skip (arena.top s.mem) (s.regs 4) = free at small away
  have spare : free % 8 = 0 := by
    rw [← free_eq]
    unfold skip
    split <;> rfl
  have place : (arena.top s.mem + word free).toNat = (arena.top s.mem).toNat + free := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have object : Span (fun x => (x.toNat < 2 ^ 47 ∧ permissions.readable x) ∧ ¬protect x)
      (arena.top s.mem + word free) 24 := by
    refine interval (by omega) fun x lo hi => ⟨⟨by omega, ?_⟩, fun mine => ?_⟩
    · change 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47
      omega
    · have := (fixed x mine).1
      omega
  refine ⟨_, rfl, ?_⟩
  rw [box_reply at_, free_eq]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x mine => ?_⟩,
    ⟨fun zero => ?_, object.mono fun _ h => h.1, object.mono fun _ h => h.2⟩, ?_, away,
    fun off fits => ?_⟩
  · have place := (fixed x mine).1
    exact take_same (m := s.mem) (f := fun i => s.mem (s.regs 3 + word (i - free))) small
      (fixed x mine).2 (by omega)
  · have := congrArg BitVec.toNat zero
    change (arena.top s.mem + word free).toNat = 0 at this
    omega
  · change (arena.top s.mem + word free).toNat % 8 = 0
    omega
  have word_off : word off.toNat = off := BitVec.ofNat_toNat _ _ |>.trans (BitVec.setWidth_eq _)
  rw [← word_off]
  refine Services.copied (fun j lt => ?_) fits
  have back : (arena.top s.mem + word free + word j - arena.top s.mem).toNat = free + j := by
    rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, word, word, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat]
    omega
  change arena.take s.mem (free + 24) (fun i => s.mem (s.regs 3 + word (i - free)))
    (arena.top s.mem + word free + word j) = _
  rw [GoBump.take, back, ite_eq_left (by omega), Nat.add_sub_cancel_left]

end BtcLean.Impl.ISA.X86.Model
