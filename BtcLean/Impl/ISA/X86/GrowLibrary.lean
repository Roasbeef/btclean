import BtcLean.Impl.ISA.GoHeapGuarded
import BtcLean.Impl.ISA.X86.GrowCalls
import BtcLean.Impl.ISA.X86.TaprootLibrary

/-!
  # The library serves the growth of a bytes.Buffer on x86-64

  Checked claims:
  * For every usable arena, the library of the model gives an array for an append
    to a nil slice, clears an array and reports that there is no panic.
  * These contracts also hold for the guarded view of the heap.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.GoHeap
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

namespace Services

variable {p : Permissions} {A : GoBump writerAssert} {I : Word → Prop} {start m : Memory}
  {s : State} {depth top : Nat} {base a b c : Word} {code : Array (BitVec 8)}

private theorem back (e : GoEnter p A.heap depth top base code I start s) :
    Back s (ret s a b c m) := ⟨rfl, rfl, rfl, e.run.low, e.run.high⟩

/-- The library gives a new array for an append to a nil slice. -/
theorem grow_services (u : Usable p A) : GrowsBytes p (loopLibrary A) A.heap depth := by
  intro n I start s e nil size cap more type some' small _ room
  have count : (s.regs 3).toNat = n := by
    rw [size]
    exact Nat.mod_eq_of_lt (by omega)
  have le : n ≤ rounded n := by
    unfold rounded
    omega
  obtain ⟨-, read, write, free, live, -, effect⟩ := A.take_spec (C := writerAssert) (p := p)
    (m := s.mem) (n := n) (sp := s.regs 4) (rs := [(s.regs 4 + 8, 40)]) u.1 u.2 (room n le)
    fun _ => 0
  refine Library.over_own (t := ret s (A.top s.mem) (s.regs 3) (s.regs 3)
    (A.take s.mem n fun _ => 0)) ?_
    ⟨back e, size, n, size, le_rfl, le, ⟨read, write, free, live⟩, effect⟩
  unfold loopReply programReply
  rw [e.run.pc, type, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left (c := _ ∧ _ ∧ s.regs 1 = 0) ⟨rfl, rfl, cap⟩, count]

/-- The library clears an array. -/
theorem clear_services : Clears p (loopLibrary A) A.heap := by
  intro I start s e _ _
  refine taproot_own (by unfold Late; decide) e.run.pc (fun _ => by decide)
    (t := ret s 0 0 0 (LegacyBuffer.clear s.mem (s.regs 0) (s.regs 3))) ?_
    ⟨back e, .framed (LegacyBuffer.clear_frame _ _ _) (.head _)⟩
  unfold taprootReply
  dsimp only
  rw [e.run.pc]
  iterate 15 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl]

/-- The library reports no panic. -/
theorem recover_services : Recovers p (loopLibrary A) A.heap depth := by
  intro I start s e
  refine taproot_own (by unfold Late; decide) e.run.pc (fun _ => by decide)
    (t := ret s 0 0 0 s.mem) ?_ ⟨back e, rfl, .refl⟩
  unfold taprootReply
  dsimp only
  rw [e.run.pc]
  iterate 16 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl]

end Services

variable {p : Permissions} {lib : Library} {H : GoHeap} {d : Nat}

/-- The guarded view of the heap. -/
local notation "G" => GoHeap.guarded H writerAssert p

/-- The allocator serves the append to a nil slice for the guarded view. -/
theorem GrowsBytes.guarded (h : GrowsBytes p lib H d) : GrowsBytes p lib G d := by
  intro n I start s e nil size cap more type some' small desc room
  obtain ⟨ready, reply, all⟩ := h n I start s ⟨e.run, e.loaded, e.canonical, e.frame.unguard⟩ nil
    size cap more type some' small desc fun k le => (room k le).trans guarded_le
  refine ⟨ready, reply, fun t same => ?_⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := all t same
  exact ⟨r1, r2, r3, r4, r5, r6, ⟨r7.read, r7.write, r7.free, r7.live⟩, r8.guarded⟩

/-- memclrNoHeapPointers serves its calls for the guarded view. -/
theorem Clears.guarded (h : Clears p lib H) : Clears p lib G := fun I start s e =>
  h I start s ⟨e.run, e.loaded, e.canonical, e.frame.unguard⟩

/-- gorecover serves its calls for the guarded view. -/
theorem Recovers.guarded (h : Recovers p lib H d) : Recovers p lib G d := by
  intro I start s e
  obtain ⟨ready, reply, all⟩ := h I start s ⟨e.run, e.loaded, e.canonical, e.frame.unguard⟩
  exact ⟨ready, reply, fun t same => ⟨(all t same).1, (all t same).2.1, (all t same).2.2.guarded⟩⟩

end BtcLean.Impl.ISA.X86
