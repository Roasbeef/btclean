import BtcLean.Impl.ISA.RV64.CoreShaLibrary
import BtcLean.Impl.ISA.RV64.XOnlyCall
import BtcLean.Impl.ISA.RV64.XOnlyCtorFrame
import BtcLean.Impl.ISA.RV64.XOnlyGlobals

/-!
  # The RV64 XOnlyPubKey constructor copies its span

  The object lies in the frame of the caller. The constructor clears it
  and copies the 32 bytes of the span into it.

  Checked claims:
  * After the return the object holds the bytes of the span.
  * Only the object and the stack below the caller's frame change.
-/

namespace BtcLean.Impl.ISA.RV64.XOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Secp256k1 (Point)
open CoreSha (saved)
open Hasher (Env Point)
open ShaReply (argument)
open StackBlock (Foreign Within Nested spots clearSpot spots_cover)

set_option maxRecDepth 65536

/-- The ranges that the constructor and its calls may change. The object is
at offset `o` from the bottom of the constructor's frame. -/
abbrev ctorWrites (o : Word) : List (Word × Nat) := [(low.1, 49232), (o, 32)]

/-- The object lies above the frame of the constructor. -/
structure Clears (o : Word) : Prop where
  /-- It is clear of the frame and of the stack below it. -/
  under : ∀ i : Fin 32, 49232 ≤ (o + BitVec.ofNat 64 i.val - low.1).toNat
  /-- The frame is clear of it. -/
  slots : ∀ i : Fin 80, 32 ≤ (0#64 + BitVec.ofNat 64 i.val - o).toNat

instance (o : Word) : Decidable (Clears o) :=
  decidable_of_iff (_ ∧ _) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.under, h.slots⟩⟩

/-- A call of the constructor. The stack pointer at entry is `sp + 80`. The
block of `n` bytes above `sp` includes the frame of the caller. -/
structure CtorRequest (p : Permissions) (sp cell : Word) (n : Nat) (s : State) (o src : Word) :
    Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = ctorBase
  /-- The caller's stack pointer. -/
  top : s.regs 2 = sp + 80#64
  /-- The code of the constructor is mapped. -/
  env : Env ctorRoutine p sp s.mem
  /-- The stack of the constructor, its calls and its caller. -/
  room : Room p sp n
  /-- The linked data. -/
  globals : Globals p (zone n) sp cell s.mem
  /-- RA is an instruction address. -/
  link : (s.regs 1).toNat % 2 = 0
  /-- A0 is the object. -/
  objArg : s.regs 10 = sp + o
  /-- A1 is the span. -/
  srcArg : s.regs 11 = src
  /-- A2 is its length. -/
  lenArg : s.regs 12 = 32
  /-- The object is in the block. -/
  inside : Within (zone n) (ctorWrites o)
  /-- It lies above the frame of the constructor. -/
  apart : Clears o
  /-- The span is a caller range. -/
  source : Foreign p.readable (zone n) sp src 32

/-- The state after the return, for the call in `s`. -/
structure CtorReply (sp : Word) (s : State) (o src : Word) (u : State) : Prop where
  /-- Control is at the caller's link. -/
  pc : u.pc = s.regs 1
  /-- The frame is released. -/
  top : u.regs 2 = s.regs 2
  /-- Callee-saved registers have their values at entry. -/
  kept : ∀ j ∈ saved, u.regs j = s.regs j
  /-- The object holds the bytes of the span. -/
  stored : argument u.mem (sp + o) 32#64 = argument s.mem src 32#64
  /-- Only the object and the stack below the caller change. -/
  mem : Changes (spots sp (ctorWrites o)) s.mem u.mem

variable {p : Permissions} {lib : Library} {sp cell src o : Word} {s : State} {n : Nat}
  {encode : Point → Vector UInt8 64}

private theorem tall (h : Within (zone n) (ctorWrites o)) :
    80 ≤ n ∧ (o - low.1).toNat + 32 ≤ low.2 + n := by
  refine ⟨?_, h (o, 32) (by simp)⟩
  have first := h (low.1, 49232) (by simp)
  have zero : (low.1 - low.1).toNat = 0 := by decide
  have : 49232 ≤ 49152 + n := by
    calc 49232 = (low.1 - low.1).toNat + 49232 := by rw [zero]
      _ ≤ 49152 + n := first
  omega

private theorem nested (room : 80 ≤ n) : Nested (zone n) ctorRoutine.zone 0 := by
  have start : ((0#64 : Word) + Eval.WitnessHash.below.1 - low.1).toNat = 45056 := by decide
  unfold Nested
  calc ((0#64 : Word) + Eval.WitnessHash.below.1 - low.1).toNat + 4176 = 49232 := by rw [start]
    _ ≤ 49152 + n := by omega

/-- From its entry to its return, the constructor copies the span. -/
theorem construct (sha : lib.Covers (CoreSha.library p)) (cover : lib.Covers (library p encode))
    (r : CtorRequest p sp cell n s o src) : Served p lib (CtorReply sp s o src) s := by
  have start : s = ⟨ctorBase, s.regs, s.mem⟩ := by
    obtain ⟨pc, regs, mem⟩ := s
    obtain rfl : pc = ctorBase := r.pc
    rfl
  obtain ⟨room, object⟩ := tall r.inside
  have own : ∀ q ∈ spots sp (ctorWrites o), Span p.writable q.1 q.2 := by
    intro q mem
    obtain ⟨a, inside, rfl⟩ := List.mem_map.mp mem
    exact r.room.store a.1 a.2 (r.inside a inside)
  have inner {a : Word} {k : Nat} (h : Foreign p.readable (zone n) sp a k) :
      Hasher.Foreign ctorRoutine p sp a k := by
    simpa using h.nested (nested room)
  have g0 := r.globals
  obtain ⟨u, path, pc, mem, ra, top, kept, a0, a1, a2⟩ := clearSite r.env r.top r.lenArg
    (inner g0.got) g0.gotEntry (inner g0.guard) g0.round
  rw [← start] at path
  have one : Changes (spots sp (ctorWrites o)) s.mem u.mem := by
    rw [mem]
    exact spots_cover (ctorFramed_changes _ _ _ _) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨(low.1, 49232), by simp, by decide⟩)
  have env1 := r.env.after one own
  have g1 := (g0.after one own r.inside).1
  have lowEq : u.regs 2 - 4096 = sp + Eval.WitnessHash.below.1 := by
    rw [top, Eval.WitnessHash.below_eq]
  have objLow : DisjointRead (sp + low.1) 49232 (sp + o) 32 :=
    DisjointRead.atOffsets sp r.apart.under
  have obj4 : DisjointRead (sp + Eval.WitnessHash.below.1) 4096 (sp + o) 32 := by
    have := DisjointRead.storeField objLow 45056 4096 (by decide)
    rwa [BitVec.add_assoc] at this
  have entry : CoreSha.Entry p u .fill := by
    refine ⟨pc, env1.services _, by rw [top]; exact env1.aligned, by rw [ra]; decide, ?_⟩
    rw [lowEq]
    exact ⟨env1.load _ _ (by decide), env1.store _ _ (by decide)⟩
  have needs : CoreSha.Service.needs p u .fill := by
    refine ⟨?_, ?_⟩
    · rw [a0, a2, r.objArg]; exact r.room.store o 32 object
    · unfold CoreSha.Below
      rw [lowEq, a0, a2, r.objArg]
      exact obj4
  refine .code path (.cover sha ⟨_, entry, needs⟩ fun v reply => ?_)
  obtain ⟨back, both⟩ := reply
  obtain ⟨delta, -⟩ := both .fill pc
  have ranges : CoreSha.Service.writes u .fill =
      spots sp [Eval.WitnessHash.below, (o, 32)] := by
    simp only [CoreSha.Service.writes, lowEq, a0, a2, r.objArg]
    rfl
  rw [ranges] at delta
  have two : Changes (spots sp (ctorWrites o)) u.mem v.mem := by
    refine spots_cover delta ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨(low.1, 49232), by simp, by decide⟩, ⟨(o, 32), by simp, by simp⟩⟩
  have env2 := env1.after two own
  obtain ⟨g2, still2⟩ := g1.after two own r.inside
  have still1 := (g0.after one own r.inside).2
  have held := (ctorFramed_kept s.mem sp (readLE s.mem cell 8) s.regs)
  rw [← mem] at held
  have objFrame : DisjointRead (sp + o) 32 (sp + 0#64) 80 := DisjointRead.atOffsets sp r.apart.slots
  have slot (a : Nat) (fit : a + 8 ≤ 80)
      (clear : ∀ i : Fin 8, Eval.WitnessHash.below.2 ≤
        (BitVec.ofNat 64 a + BitVec.ofNat 64 i.val - Eval.WitnessHash.below.1).toNat) :
      Clear (spots sp [Eval.WitnessHash.below, (o, 32)]) (sp + BitVec.ofNat 64 a) 8 := by
    intro q mem
    simp only [spots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl
    · exact DisjointRead.atOffsets sp clear
    · have := objFrame.field a 8 fit
      rwa [BitVec.add_zero] at this
  replace held := held.after delta (by
    simp only [Hasher.slots, ctorTable, List.map_cons, List.map_nil, List.forall_mem_cons]
    exact ⟨slot 24 (by decide) (by decide), slot 32 (by decide) (by decide),
      slot 40 (by decide) (by decide), slot 48 (by decide) (by decide),
      slot 56 (by decide) (by decide), slot 64 (by decide) (by decide),
      slot 72 (by decide) (by decide), by simp⟩)
  have pt : Point ctorRoutine sp s.mem (spots sp (ctorWrites o))
      (ctorLive s.regs (sp + o) src cell) 54#64 v :=
    ⟨back.pc.trans ra, back.top.trans top, fun j at_ => by
      rw [back.kept j at_, kept j at_, r.objArg, r.srcArg], one.trans two⟩
  obtain ⟨w, path, wpc, wmem, wra, wtop, wkept, b0, b1, b2⟩ := moveSite pt env2 held rfl
    ⟨g0.round, g0.guard.1⟩ (still2.trans still1)
  have three := one.trans two
  rw [← wmem] at three g2
  have part {a : Word} {k : Nat} (h : DisjointRead (sp + low.1) 49232 a k) :
      DisjointRead (sp + 80#64 + low.1) 49152 a k := by
    have := h.storeField 80 49152 (by decide)
    rwa [BitVec.add_assoc, BitVec.add_comm low.1, ← BitVec.add_assoc] at this
  have away := r.source.2.clear r.inside
  refine .code path (serve cover (r.room.release room (by decide)) g2.linked (k := .move) wpc wtop
    (by rw [wra]; exact r.link) ?_ ?_)
  · refine ⟨?_, ?_, ?_⟩
    · rw [b0, b2]; exact r.room.store o 32 object
    · rw [b0, b2]; exact below wtop (part objLow)
    · rw [b1, b2]
      exact ⟨r.source.1, below wtop (part (away (sp + low.1, 49232) (by simp [spots])))⟩
  intro x back2 delta2 effect
  obtain ⟨moved, -⟩ := effect
  rw [b0, b1, b2] at moved
  refine .done ⟨back2.pc.trans wra, back2.top.trans (wtop.trans r.top.symm),
    fun j at_ => (back2.kept j at_).trans (wkept j at_), moved.trans (three.argument away), ?_⟩
  refine three.trans fun y gap => delta2 y ?_
  have big := gap (sp + low.1, 49232) (by simp [spots])
  have small := gap (sp + o, 32) (by simp [spots])
  intro q mem
  simp only [Service.writes, scratch, List.mem_cons, List.not_mem_nil, or_false, wtop, low_eq,
    b0, b2] at mem
  rcases mem with rfl | rfl
  · have := StackBlock.outer (n := 49232) big (k := 49152) (off := 80) (by decide)
    rwa [BitVec.add_assoc, BitVec.add_comm low.1, ← BitVec.add_assoc] at this
  · exact small

end BtcLean.Impl.ISA.RV64.XOnly
