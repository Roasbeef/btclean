import BtcLean.Impl.ISA.GoHeapGuarded
import BtcLean.Impl.ISA.X86.FetchAllCalls
import BtcLean.Impl.ISA.X86.LoopLibrary
import BtcLean.Impl.ISA.X86.SigHashesBodyTools

/-!
  # The services for a caller without cached hashes in one library on x86-64

  If the caller passes no cached hashes, then NewEngine asks the fetcher for every
  spent output and allocates an object for the hashes. The model of the Go runtime
  answers these two calls as well. Its fetcher returns the same record for every
  outpoint.

  Checked claims:
  * The library makes the object for the hashes, also with the guarded view of the
    heap.
  * If the object of the fetcher is the record of one output, then the fetcher finds
    this output.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.GoHeap
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SigHashes (OutputAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.FetchAll (Fetches Handed)
open BtcLean.Impl.ISA.X86.SigHashes (Allocates hashesType)
open BtcLean.Serialize

variable {p : Permissions} {A : GoBump writerAssert} {lib : Library} {H : GoHeap}
  {I : Word → Prop} {start : Memory} {type : Word × Array (BitVec 8)} {depth size fee most : Nat}
  {obj : Word} {out : TxOut}

/-- The library makes the object for the hashes of a transaction. -/
theorem makes_hashes (u : Usable p A) :
    Allocates p (loopLibrary A) A.heap depth hashesType 256 := by
  intro J m s e kind _ _ room
  obtain ⟨lined, read, write, free, live, zero, effect⟩ := A.take_spec (C := writerAssert)
    (p := p) (m := s.mem) (n := 256) (sp := s.regs 4) (rs := [(s.regs 4 + 8, 8)]) u.1 u.2 room
    fun _ => 0
  have eq : next A s = ret s (A.top s.mem) (word 256) (word 256) (A.take s.mem 256 fun _ => 0) := by
    unfold next
    dsimp only
    rw [e.run.pc]
    iterate 3 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl, kind]
    rfl
  refine Library.over_pass (no_loop e.run.pc (by unfold Quiet; decide) fun _ => by
    rw [kind]; decide) (Library.over_pass (no_object e.run.pc (by rw [kind]; decide))
      ⟨trivial, ⟨_, rfl⟩, fun t same => ?_⟩)
  rw [show t = _ from same, eq]
  exact ⟨⟨rfl, rfl, rfl, e.run.low, e.run.high⟩, fun _ => lined, read, write, free, live, zero,
    effect⟩

/-- An allocation also works for the guarded view of the heap. -/
theorem _root_.BtcLean.Impl.ISA.X86.SigHashes.Allocates.guarded
    (h : Allocates p lib H depth type size) :
    Allocates p lib (H.guarded writerAssert p) depth type size := by
  intro J m s e kind image span room
  obtain ⟨ready, some, all⟩ := h J m s ⟨e.run, e.loaded, e.canonical, e.frame.unguard⟩ kind image
    span (room.trans guarded_le)
  refine ⟨ready, some, fun t reply => ?_⟩
  obtain ⟨back, lined, read, write, free, live, zero, effect⟩ := all t reply
  exact ⟨back, lined, read, write, free, live, zero, effect.guarded⟩

/-- The fetcher returns its object. If the object is the record of `out`, then the fetcher finds
`out` for every outpoint. -/
theorem fetches_record
    (held : OutputAt (fun x => p.readable x ∧ I x) start obj out most) :
    Fetches p (loopLibrary A) H I start depth fee most fetchAt obj fun _ => some out := by
  intro s found e arg answer _
  obtain rfl := Option.some.inj answer
  have eq : next A s = ret s (s.regs 0) 0 0 s.mem := by
    unfold next
    dsimp only
    rw [e.run.pc]
    iterate 16 rw [ite_eq_right (by decide)]
    rw [ite_eq_left rfl]
  refine Library.over_pass (no_loop e.run.pc (by unfold Quiet; decide) fun no => absurd no (by
    decide)) (Library.over_pass (no_reply e.run.pc (by decide)) ⟨trivial, ⟨_, rfl⟩, fun t same =>
      ?_⟩)
  rw [show t = _ from same, eq]
  refine ⟨⟨rfl, rfl, rfl, e.run.low, e.run.high⟩, ?_, GoEffect.refl.weaken (Nat.zero_le _)⟩
  change OutputAt (Handed p H I s.mem s.mem) s.mem (s.regs 0) out most
  rw [arg]
  exact held.kept fun x ⟨read, mine⟩ => ⟨⟨read, .inl mine⟩, e.frame.same x mine⟩

end BtcLean.Impl.ISA.X86.Services
