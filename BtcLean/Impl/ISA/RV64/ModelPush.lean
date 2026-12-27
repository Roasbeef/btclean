import BtcLean.Impl.ISA.RV64.EngineRefusal
import BtcLean.Impl.ISA.RV64.ModelObjects

/-!
  # The push of a redeem script in the example on RV64

  For a witness program inside P2SH, NewEngine builds the push of the redeem script again and
  compares it with the input script. It asks the runtime for one byte, for a longer array and
  for a copy.

  Checked claims:
  * The runtime of the example answers these three requests after the four objects.
  * After the answers the counter is at most seven words higher, the records are valid, and
    no byte below the arena has changed.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead)
open BtcLean.Impl.ISA.RV64.BuildWitness (frame helperLive pushFrame)
open BtcLean.Impl.ISA.RV64.CanonicalPush (ByteCall CopyCall GrowCall Grown Room framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime (object plan plan_object ret)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {s t u start stop : State} {m : Memory} {n k : Nat} {x g src b : Word}
  {protect Q : Word → Prop} {r : Nat → Word} {vm pair main alt : Word}

/-- A stack range of a callee of NewEngine is not in the part of the arena that is in use. -/
private theorem busy_stack {p : Word} (busy : ∀ x, protect x → Busy k x)
    (low : 0xa0000000000000 ≤ p.toNat) (high : p.toNat + n ≤ 0xd0000000000000) :
    ∀ x, withObject protect p n x → Busy k x := by
  rintro x (old | ⟨i, lt, rfl⟩)
  · exact busy x old
  have at_ : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨.inr (by omega), fun mine => ?_⟩
  have := records mine
  omega

/-- The bytes that the runtime must keep are in use. -/
theorem busy_framed : ∀ x, framed (helperLive (roots live (spot 0) (spot 55)) (frame root))
    (pushFrame (frame root)) x → Busy 6070 x := by
  have more : ∀ x, roots live (spot 0) (spot 55) x → Busy 6070 x := fun x mine => by
    obtain ⟨place, free⟩ := busy_objects x mine
    exact ⟨by omega, free⟩
  exact busy_stack (busy_stack (busy_stack more (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide)

private theorem later (busy : ∀ x, protect x → Busy k x) (more : k ≤ n) :
    ∀ x, protect x → Busy n x := fun x mine => by
  obtain ⟨place, free⟩ := busy x mine
  exact ⟨by omega, free⟩

/-- A new array of the arena. -/
private theorem room_at (used : arena.used m = k) (few : k + (n + 7) / 8 ≤ 7 * 2 ^ 49 - 2 ^ 23)
    (busy : ∀ x, protect x → Busy k x) (low : 0xa0000000000000 ≤ b.toNat) :
    Room permissions protect b (arena.top m) n := by
  obtain ⟨top, -, -, storage, write, -⟩ := fresh used few busy fun _ => 0
  refine ⟨storage, write, fun j lt => ?_⟩
  have := b.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The answer to the request for one byte. -/
private theorem byte_reply (call : ByteCall permissions b g s) (used : arena.used s.mem = k)
    (few : k + 1 ≤ 7 * 2 ^ 49 - 2 ^ 23) :
    respond s = some (ret s (arena.top s.mem) 0 0 (arena.take s.mem 1 fun _ => 0)) := by
  refine respond_of ?_ (fresh_spares (n := 1) used few _)
  obtain ⟨⟨pc, -⟩, kind, -⟩ := call
  unfold answer
  rw [ite_eq_right (by rw [pc]; decide), ite_eq_right (by rw [pc]; decide),
    ite_eq_right (by rw [pc]; decide), plan_object pc (n := 1) (by rw [kind]; decide),
    Option.map_some]

/-- The answer to the request for more room. -/
private theorem grow_reply (call : GrowCall permissions b g n s) (small : n < 2 ^ 32)
    (used : arena.used s.mem = k) (few : k ≤ 2 ^ 32) :
    respond s = some (ret s (arena.top s.mem) (word (n + 1)) (word (n + 1))
      (arena.take s.mem (n + 1) fun i => s.mem (s.regs 10 + word i))) := by
  refine respond_of ?_ (fresh_spares used (by omega) _)
  obtain ⟨⟨pc, -⟩, size, -⟩ := call
  unfold answer
  rw [ite_eq_right (by rw [pc]; decide), ite_eq_right (by rw [pc]; decide), ite_eq_left pc, size,
    show (word (n + 1)).toNat = n + 1 by rw [word, BitVec.toNat_ofNat]; omega]

/-- A copy leaves the bytes below the arena alone. -/
private theorem copy_low (call : CopyCall permissions b g src n s) (small : n < 2 ^ 32)
    (low : x.toNat < 0x4000000) :
    LegacyBuffer.move s.mem (s.regs 10) src (word n) x = s.mem x := by
  obtain ⟨-, -, -, -, write⟩ := call
  unfold LegacyBuffer.move
  refine ite_eq_right fun hit => ?_
  have size : (word n).toNat = n := by rw [word, BitVec.toNat_ofNat]; omega
  rw [size] at hit
  have here := write.2 _ hit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at here
  change 0x4000000 ≤ x.toNat at here
  omega

/-- The answer to the request for a copy. -/
private theorem copy_reply (call : CopyCall permissions b g src n s)
    (small : n < 2 ^ 32) :
    respond s = some (ret s 0 0 0 (LegacyBuffer.move s.mem (s.regs 10) src (word n))) := by
  refine respond_of ?_ fun x mine => copy_low call small mine.1
  obtain ⟨⟨pc, -⟩, from', size, -⟩ := call
  unfold answer
  rw [ite_eq_right (by rw [pc]; decide), ite_eq_right (by rw [pc]; decide),
    ite_eq_right (by rw [pc]; decide), plan, ite_eq_left pc, from', size,
    Option.map_some]

/-- After the four objects the runtime answers the three requests for a short push. -/
theorem push_runtime (used : arena.used m = 0) (small : n ≤ 75) :
    PushRuntime permissions live respond root r m src n := by
  intro vm pair main alt s via u₁ run₁ one
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, now, -⟩ := stacks_place used via
  have use₁ := (frozen_used run₁).trans now
  have low : 0xa0000000000000 ≤ (pushFrame (frame root)).toNat := by decide
  obtain ⟨-, use₂, keeps, -⟩ := fresh (n := 1) use₁ (by decide) busy_framed fun _ => 0
  refine ⟨_, byte_reply one use₁ (by decide), ⟨rfl, rfl, rfl, keeps⟩,
    room_at (n := 1) use₁ (by decide) busy_framed low, fun u₂ run₂ two => ?_⟩
  have use₃ := (frozen_used run₂).trans use₂
  have busy := later busy_framed (show 6070 ≤ 6070 + (1 + 7) / 8 by decide)
  obtain ⟨-, -, keeps', -, -, bytes, -⟩ := fresh (n := n + 1) use₃ (by omega) busy
    fun i => u₂.mem (u₂.regs 10 + word i)
  refine ⟨_, grow_reply two (by omega) use₃ (by decide), ⟨⟨rfl, rfl, rfl, keeps'⟩, rfl,
    room_at use₃ (by omega) busy low, ?_⟩, fun u₃ run₃ three => ?_⟩
  · have first := bytes 0 (by omega)
    simp only [show ∀ a : Word, a + word 0 = a from fun a => BitVec.add_zero a] at first
    exact first
  exact ⟨_, copy_reply three (by omega), ⟨rfl, rfl, rfl, fun _ none => none.elim⟩, rfl⟩

/-- What holds of the memory after the push. -/
theorem push_place (used : arena.used s.mem = 6070) (small : n ≤ 75)
    (answers : PushAnswers permissions respond root r src n s t) :
    (6070 ≤ arena.used t.mem ∧ arena.used t.mem ≤ 6081) ∧ arena.Valid t.mem ∧
      ∀ x, x.toNat < 0x4000000 → ¬arena.Record x → t.mem x = s.mem x := by
  obtain ⟨u₁, v₁, u₂, v₂, u₃, v₃, run₁, one, eq₁, run₂, two, eq₂, run₃, three, eq₃, run₄⟩ :=
    answers
  have use₁ := (frozen_used run₁).trans used
  obtain rfl := Option.some.inj (eq₁.symm.trans (byte_reply one use₁ (by decide)))
  have base (k : Nat) : ∀ x : Word, x.toNat < 0x4000000 ∧ ¬arena.Record x → Busy k x :=
    fun x mine => ⟨.inl (by omega), mine.2⟩
  obtain ⟨-, use₂, keeps₁, -⟩ := fresh (n := 1) use₁ (by decide) (base _) fun _ => 0
  have use₃ := (frozen_used run₂).trans use₂
  obtain rfl := Option.some.inj (eq₂.symm.trans (grow_reply two (by omega) use₃ (by decide)))
  obtain rfl := Option.some.inj (eq₃.symm.trans (copy_reply three (by omega)))
  obtain ⟨-, use₄, keeps₂, -, -, -, valid⟩ := fresh (n := n + 1) use₃ (by omega) (base _)
    fun i => u₂.mem (u₂.regs 10 + word i)
  have still : ∀ x : Word, x.toNat < 0x4000000 →
      t.mem x = arena.take u₂.mem (n + 1) (fun i => u₂.mem (u₂.regs 10 + word i)) x := fun x low =>
    ((frozen run₄ low).trans (copy_low three (by omega) low)).trans (frozen run₃ low)
  refine ⟨?_, valid.same fun x mine => still x (by have := records mine; omega),
    fun x low free => ?_⟩
  · rw [used_same still, use₄]
    omega
  · exact (still x low).trans ((keeps₂ x ⟨low, free⟩).trans ((frozen run₂ low).trans
      ((keeps₁ x ⟨low, free⟩).trans (frozen run₁ low))))

/-- What holds of the memory when NewEngine has the answers to all its requests. -/
theorem rest_place (used : arena.used m = 0)
    (via : ViaStacks permissions live respond root vm pair main alt r m s)
    (rest : Rest permissions respond root r s t) :
    (vm = spot 0 ∧ pair = spot 55 ∧ main = spot 61 ∧ alt = spot 3070) ∧
      (6070 ≤ arena.used t.mem ∧ arena.used t.mem ≤ 6081) ∧ arena.Valid t.mem := by
  obtain ⟨place, now, valid⟩ := stacks_place used via
  rcases rest with rfl | ⟨src, n, small, answers⟩
  · exact ⟨place, by omega, valid⟩
  obtain ⟨few, valid, -⟩ := push_place now (by omega) answers
  exact ⟨place, few, valid⟩

end BtcLean.Impl.ISA.RV64.Model
