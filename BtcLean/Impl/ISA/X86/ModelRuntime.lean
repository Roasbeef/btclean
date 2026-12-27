import BtcLean.Impl.ISA.Spend.Box
import BtcLean.Impl.ISA.X86.EngineStacks
import BtcLean.Impl.ISA.X86.GoServicesCalls
import BtcLean.Impl.ISA.X86.ModelMemory
import BtcLean.Impl.ISA.X86.Responds

/-!
  # The example runtime inside the engine

  The program cannot write the records of the allocator. So the counter stays
  the same between two runtime calls, and each call adds its words to it.

  Checked claims:
  * The runtime answers each allocation of the engine with the next free words.
  * An answer leaves every address in use alone.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (withObject)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Storage)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.Services (next library)

/-- The runtime as a function. -/
def respond (s : State) : Option State := some (next arena s)

/-- The library of this function. -/
theorem respond_library : Responds respond = library arena := by
  unfold Responds library
  congr 1
  · funext s
    exact propext ⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩
  funext s t
  exact propext ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some h.symm⟩

variable {s t : State} {m : Memory} {n k cap : Nat} {x : Word} {protect : Word → Prop}
  {f : Nat → BitVec 8}

/-- The program cannot write a byte below the arena. -/
theorem frozen (run : CheckedTrace permissions s t) (low : x.toNat < 0x4000000) :
    t.mem x = s.mem x :=
  run.frame fun write => by have := write.1; omega

/-- The program cannot change the counter. -/
theorem frozen_used (run : CheckedTrace permissions s t) : arena.used t.mem = arena.used s.mem := by
  have same : readLE t.mem counter 8 = readLE s.mem counter 8 := by
    refine Spend.TxRead.Spans.keep (P := fun x => x.toNat < 0x4000000) (fun x low =>
      frozen run low) ?_
    exact interval (by decide) fun x _ hi => hi.trans (by decide)
  unfold GoBump.used
  rw [show arena.slot = counter from rfl, same]

/-- A valid cache stays valid while the program runs. -/
theorem cached_frozen (run : CheckedTrace permissions s t)
    (h : writerAssert.Cached permissions arena.heap s.mem) :
    writerAssert.Cached permissions arena.heap t.mem :=
  h.same fun x mine => frozen run (by have := records mine; omega)

/-- The bytes in use when the counter is `k`, apart from the records. -/
def Busy (k : Nat) (x : Word) : Prop :=
  (x.toNat < 0x4000000 + 8 * k ∨ 0x4000000 + 8 * 0xf1fff800000 + 0x1000 ≤ x.toNat) ∧
    ¬arena.Record x

/-- The arena can be used, and the records can be read. -/
theorem usable : Services.Usable permissions arena := by
  refine ⟨fun x mine => ?_, fun x low high => ?_⟩
  · have := records mine
    change 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47
    omega
  change 0x4000000 ≤ x.toNat at low
  change x.toNat < 0x4000000 + 8 * 0xf1fff800000 at high
  exact ⟨show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega,
    show _ ∧ x.toNat < 2 ^ 47 from ⟨low, by omega⟩⟩

/-- The next object. -/
theorem fresh (used : arena.used m = k) (few : k + (n + 7) / 8 ≤ 0xf1fff800000)
    (busy : ∀ x, protect x → Busy k x) (f : Nat → BitVec 8) :
    (arena.top m).toNat = 0x4000000 + 8 * k ∧ arena.used (arena.take m n f) = k + (n + 7) / 8 ∧
      Tokenizer.Keeps protect m (arena.take m n f) ∧
      Storage protect (fun a => a.toNat < 2 ^ 47 ∧ permissions.readable a) (arena.top m) n ∧
      Span (fun a => a.toNat < 2 ^ 47 ∧ permissions.writable a) (arena.top m) n ∧
      ∀ i, i < n → arena.take m n f (arena.top m + word i) = f i := by
  have room : arena.heap.charge n ≤ arena.heap.room m := by
    change 8 * ((n + 7) / 8) ≤ 8 * (0xf1fff800000 - arena.used m)
    omega
  have top : (arena.top m).toNat = 0x4000000 + 8 * k := by
    change (word (0x4000000 + 8 * arena.used m)).toNat = _
    rw [used, word, BitVec.toNat_ofNat]
    omega
  obtain ⟨-, read, write, -, -, bytes, effect⟩ := arena.take_spec (p := permissions) (sp := 0)
    (rs := []) usable.1 usable.2 room f
  refine ⟨top, by rw [arena.take_used room, used], fun x mine => ?_, ⟨?_, user.read read, ?_⟩,
    user.write write, bytes⟩
  · obtain ⟨place, free⟩ := busy x mine
    refine effect.kept x ⟨?_, free, .inr (Nat.zero_le _)⟩ (by simp [Outside])
    change x.toNat < 0x4000000 + 8 * arena.used m ∨ _
    rw [used]
    exact place
  · intro zero
    rw [zero] at top
    change 0 = _ at top
    omega
  refine interval (by omega) fun x lo hi mine => ?_
  have := (busy x mine).1
  omega

end BtcLean.Impl.ISA.X86.Model
