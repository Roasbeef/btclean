import BtcLean.Impl.ISA.X86.HashExists
import BtcLean.Impl.ISA.X86.HashHost
import BtcLean.Impl.ISA.X86.LoopLibrary

/-!
  # The model of the Go runtime can host btcd's hash functions on x86-64

  The linked code of the hash functions calls the allocator once, and it keeps its own code in
  memory while the runtime works. The model of the runtime meets these conditions, if its own
  replies to the hash functions are left out.

  Checked claims:
  * No reply of the model changes the thread base or the direction flag.
  * The model gives a new slice for a hash.
  * The model is a host for the hash functions of the goroutine that its heap names.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide (writes)

variable {p q : Permissions} {A : GoBump writerAssert} {s t : State} {g : Word}

private theorem tag_still {group : Word} {key : List UInt8} :
    (tagAt s group key).fsBase = s.fsBase ∧ (tagAt s group key).regs 48 = s.regs 48 := by
  unfold tagAt
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

private theorem tweak_still {out : Option (Bool × List UInt8)} :
    (tweakAt s out).fsBase = s.fsBase ∧ (tweakAt s out).regs 48 = s.regs 48 := by
  unfold tweakAt
  split <;> exact ⟨rfl, rfl⟩

private theorem picked {c : Prop} [Decidable c] {a b : State}
    (one : a.fsBase = s.fsBase ∧ a.regs 48 = s.regs 48)
    (two : b.fsBase = s.fsBase ∧ b.regs 48 = s.regs 48) :
    (if c then a else b).fsBase = s.fsBase ∧ (if c then a else b).regs 48 = s.regs 48 := by
  split <;> assumption

/-- The model of the runtime changes neither the thread base nor the direction flag. -/
theorem next_still : (next A s).fsBase = s.fsBase ∧ (next A s).regs 48 = s.regs 48 := by
  unfold next
  dsimp only
  repeat' refine picked ?_ ?_
  all_goals exact ⟨rfl, rfl⟩

private theorem chosen {c : Prop} [Decidable c] {a b : Option State}
    (one : ∀ t, a = some t → t.fsBase = s.fsBase ∧ t.regs 48 = s.regs 48)
    (two : ∀ t, b = some t → t.fsBase = s.fsBase ∧ t.regs 48 = s.regs 48) :
    ∀ t, (if c then a else b) = some t → t.fsBase = s.fsBase ∧ t.regs 48 = s.regs 48 := by
  split <;> assumption

private theorem hash_still :
    ∀ t, hashReply A s = some t → t.fsBase = s.fsBase ∧ t.regs 48 = s.regs 48 := by
  unfold hashReply
  dsimp only
  repeat' refine chosen ?_ ?_
  all_goals
    rintro t ⟨⟩
    try exact ⟨rfl, rfl⟩

private theorem more_still :
    ∀ t, loopReply A s = some t → t.fsBase = s.fsBase ∧ t.regs 48 = s.regs 48 := by
  unfold loopReply programReply taprootReply
  dsimp only
  repeat' refine chosen ?_ ?_
  all_goals
    rintro t ⟨⟩
    try first | exact ⟨rfl, rfl⟩ | exact tag_still | exact tweak_still

/-- No reply changes the thread base or the direction flag. -/
theorem loop_still (h : (loopLibrary A).reply s t) :
    t.fsBase = s.fsBase ∧ t.regs 48 = s.regs 48 := by
  rcases h with one | ⟨-, one | ⟨-, rfl⟩⟩
  · exact more_still _ one
  · exact hash_still _ one
  exact next_still

/-- The model gives a new slice for a hash. -/
theorem grows_hash (u : Usable p A) :
    GrowsHash p (tamed p (A.heap.guarded writerAssert p) (loopLibrary A))
      (A.heap.guarded writerAssert p) := by
  intro s pc zero size cap type room
  have wide := room.trans GoHeap.guarded_le
  obtain ⟨-, read, write, free, live, -, effect⟩ := A.take_spec (C := writerAssert)
    (p := p) (m := s.mem) (n := 32) (sp := s.regs 4) (rs := [(s.regs 4 + 8, 40)]) u.1 u.2 wide
    fun _ => 0
  have tame := tame_take u wide fun _ => 0
  have reply : loopReply A s = some (ret s (A.top s.mem) 32 32 (A.take s.mem 32 fun _ => 0)) := by
    unfold loopReply programReply
    rw [pc, type, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (c := _ ∧ _ ∧ s.regs 1 = 0) ⟨rfl, rfl, cap⟩, size]
    rfl
  have old : Answers (loopLibrary A) s
      (· = ret s (A.top s.mem) 32 32 (A.take s.mem 32 fun _ => 0)) :=
    Library.over_own reply rfl
  refine ⟨⟨old.1, fun t reply => ?_⟩, old.2.1, fun t reply => ?_⟩
  · rw [old.2.2 t reply]
    exact tame
  rw [old.2.2 t reply]
  exact ⟨⟨rfl, rfl, rfl, zero.1, zero.2⟩, ⟨rfl, rfl⟩, rfl, by
    change 32 ≤ (32 : Word).toNat ∧ (32 : Word).toNat < 2 ^ 63
    decide, ⟨read, write, free, live⟩, tame, effect.guarded⟩

/-- The model is a host for the hash functions. -/
theorem hosts (u : Usable p A) (user : Canonical p) (loose : p.Looser q)
    (grants : ∀ x, writes q x ↔ p.writable x ∨ A.Record x) (marks : A.marks)
    (only : ∀ g', A.routine g' → g' = g) :
    HashHost p q (A.heap.guarded writerAssert p) g
      (tamed p (A.heap.guarded writerAssert p) (loopLibrary A)) where
  user := user
  loose := loose
  grants := grants
  marks := marks
  routine := only
  low x mine := by
    have order := A.order
    have stop := A.stop
    change x.toNat < A.floor
    change A.Record x at mine
    unfold GoBump.Record at mine
    omega
  grows := grows_hash u
  kept _ t ready reply := ready.2 t reply
  still _ _ _ reply := loop_still reply

end BtcLean.Impl.ISA.X86.Services
