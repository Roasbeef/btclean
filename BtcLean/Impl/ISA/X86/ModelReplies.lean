import BtcLean.Impl.ISA.X86.ExecuteKeyOutcome
import BtcLean.Impl.ISA.X86.ModelObjects

/-!
  # The example runtime inside Execute

  Execute calls the runtime to make error values. The calls go to the same bump
  allocator as before.

  Checked claims:
  * The runtime answers each conversion of a script error, and it leaves every
    address in use alone.
  * Then the caches of the type assertions are valid.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.Services (next ret skip)

variable {s t start stop : State} {link code ptr len a : Word} {protect : Word → Prop} {n : Nat}
  {rs : List (Word × Nat)} {m heap : Memory}

private theorem box_reply (at_ : s.pc = btcdAMD64ConvTBase) :
    let free := skip (arena.top s.mem) (s.regs 4)
    next arena s = ret s (arena.top s.mem + word free) 0 0
      (arena.take s.mem (free + 24) fun i => s.mem (s.regs 3 + word (i - free))) := by
  unfold next
  dsimp only
  rw [at_]
  iterate 4 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl]

/-- A box takes at most 43 words. -/
private theorem skip_small (top sp : Word) : skip top sp + 24 ≤ 344 := by
  unfold skip
  split <;> omega

/-- The box misses the frame of the caller. -/
private theorem skip_apart {top sp : Word} (low : top.toNat < 2 ^ 60) (user : sp.toNat < 2 ^ 47) :
    DisjointRead sp 296 (top + word (skip top sp)) 24 := by
  have := skip_small top sp
  have at_ : (top + word (skip top sp)).toNat = top.toNat + skip top sp := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  refine apart (by omega) (by omega) ?_
  rw [at_]
  unfold skip
  split <;> omega

/-- The runtime answers every conversion of a script error. -/
theorem box_runtime (few : arena.used start.mem + 43 ≤ 2 ^ 42) :
    Runtime permissions respond (Busy (arena.used start.mem)) start := by
  intro s run at_ _ _ _ link _ _
  have small := skip_small (arena.top s.mem) (s.regs 4)
  obtain ⟨top, after, keeps, storage, write, bytes⟩ := fresh
    (n := skip (arena.top s.mem) (s.regs 4) + 24) (frozen_used run)
    (by omega) (fun _ h => h) fun i =>
      s.mem (s.regs 3 + word (i - skip (arena.top s.mem) (s.regs 4)))
  have user : (s.regs 4).toNat < 2 ^ 47 := by simpa using (link.2 0 (by decide)).1
  have at' : (arena.top s.mem + word (skip (arena.top s.mem) (s.regs 4))).toNat =
      (arena.top s.mem).toNat + skip (arena.top s.mem) (s.regs 4) := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  refine ⟨_, rfl, ?_⟩
  rw [box_reply at_]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, keeps⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, fun off fits => ?_⟩
  · intro zero
    have := congrArg BitVec.toNat zero
    change (arena.top s.mem + word (skip (arena.top s.mem) (s.regs 4))).toNat = 0 at this
    omega
  · exact storage.2.1.field _ 24 le_rfl
  · exact storage.2.2.field _ 24 le_rfl
  · change (arena.top s.mem + word (skip (arena.top s.mem) (s.regs 4))).toNat % 8 = 0
    rw [at']
    unfold skip
    split <;> omega
  · exact skip_apart (by omega) user
  have word_off : word off.toNat = off := BitVec.ofNat_toNat _ _ |>.trans (BitVec.setWidth_eq _)
  rw [← word_off]
  refine Services.copied (fun i lt => ?_) fits
  have := bytes (skip (arena.top s.mem) (s.regs 4) + i) (by omega)
  rw [word, BitVec.ofNat_add, ← BitVec.add_assoc, Nat.add_sub_cancel_left] at this
  exact this

/-- A valid cache stays valid while the program runs. -/
theorem cached_frozen (run : CheckedTrace permissions s t)
    (h : writerAssert.Cached permissions arena.heap s.mem) :
    writerAssert.Cached permissions arena.heap t.mem :=
  h.same fun x mine => frozen run (by have := records mine; omega)

/-- After a conversion, a few more words are in use and the caches are valid. -/
theorem converted (via : ViaConversion permissions protect respond link code ptr len start stop)
    (few : arena.used start.mem + 43 ≤ 2 ^ 42) :
    arena.used start.mem ≤ arena.used stop.mem ∧
      arena.used stop.mem ≤ arena.used start.mem + 43 ∧
        writerAssert.Cached permissions arena.heap stop.mem := by
  obtain ⟨s, t, run, at_, -, -, -, -, -, -, -, reply, -, -, rest⟩ := via
  obtain rfl := Option.some.inj reply
  have small := skip_small (arena.top s.mem) (s.regs 4)
  have before := frozen_used run
  have after := frozen_used rest
  have room : arena.heap.charge (skip (arena.top s.mem) (s.regs 4) + 24) ≤
      arena.heap.room s.mem := by
    change 8 * _ ≤ 8 * (2 ^ 42 - arena.used s.mem)
    omega
  have mem : (next arena s).mem = arena.take s.mem (skip (arena.top s.mem) (s.regs 4) + 24)
      fun i => s.mem (s.regs 3 + word (i - skip (arena.top s.mem) (s.regs 4))) := by
    rw [box_reply at_]
    rfl
  have count := arena.take_used room fun i =>
    s.mem (s.regs 3 + word (i - skip (arena.top s.mem) (s.regs 4)))
  rw [← mem] at count
  refine ⟨by omega, by omega, cached_frozen rest ?_⟩
  rw [mem]
  exact arena.take_cached usable.1 room _

end BtcLean.Impl.ISA.X86.Model
