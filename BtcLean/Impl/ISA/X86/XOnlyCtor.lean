import BtcLean.Impl.ISA.X86.WalkTactic
import BtcLean.Impl.ISA.X86.XOnlyCall
import BtcLean.Impl.ISA.X86.XOnlyCtorReply
import BtcLean.Impl.ISA.X86.XOnlyCtorRequest
import BtcLean.Impl.ISA.X86.XOnlyGlobals

/-!
  # The x86-64 constructor of XOnlyPubKey copies the key

  The constructor clears its 32 bytes, checks the length of the input and
  the stack guard, and ends in a jump to memmove. Therefore memmove
  returns to the caller of the constructor.

  Checked claims:
  * The new object holds the 32 bytes of the source.
  * Only the object and the stack block change, and the caller's
    registers are restored.
-/

namespace BtcLean.Impl.ISA.X86.XOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1 (Point)
open Eval.WitnessHash (codeAway)
open Hasher (user)
open ShaReply (argument)
open StackBlock (Foreign Away spots)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp fs obj src guard : Word} {s : State}
  {encode : Point → Vector UInt8 64} {m : Memory} {r : Nat → Word} {f : Flags}

/-- The whole body up to the jump. -/
private theorem body (text : CtorText p m) (room : Room p sp 24 8) (top : r 4 = sp + 24#64)
    (dst : r 7 = obj) (len : r 2 = 32) (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 49160) 49184 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (write : UserSpan p.writable obj 32)
    (area : DisjointRead obj 32 (sp + 8#64) 8) (gap : DisjointRead obj 32 (fs + 40#64) 8) :
    CheckedArrives p ⟨ctorBase, r, f, m, fs⟩ (fun t => t.pc = coreAMD64MemmovePLTBase ∧
      t.fsBase = fs ∧ t.regs 4 = sp + 24#64 ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      t.regs 7 = obj ∧ t.regs 6 = r 6 ∧ t.regs 2 = 32 ∧
      Changes [(sp + low.1, low.2 + 24), (obj, 32)] m t.mem) := by
  obtain ⟨code, ex⟩ := text
  x86_walk code ex room [top, StackReads.foreign away, canary, tls, true_and, len, dst]
  have w0 : UserSpan p.writable obj 16 := by simpa using write.field 0 16 (by decide)
  have w1 : UserSpan p.writable (obj + 16#64) 16 := write.field 16 16 (by decide)
  have skip (o v : Word) (heap : Memory) {a : Word} (h : DisjointRead obj 32 a 8)
      (fit : o.toNat + 8 ≤ 32) : readLE (storeLE 8 heap (obj + o) v) a 8 = readLE heap a 8 := by
    have := h.storeField o.toNat 8 fit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact this.read_store _ _
  have skip0 (v : Word) (heap : Memory) {a : Word} (h : DisjointRead obj 32 a 8) :
      readLE (storeLE 8 heap obj v) a 8 = readLE heap a 8 := by
    simpa using skip 0 v heap h (by decide)
  refine vector_next code ex w0 fun code => ?_
  x86_walk code ex room [top, StackReads.foreign away, canary, tls, true_and, len, dst]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_walk code ex room [top, skip _ _ _ area, skip0 _ _ area, skip _ _ _ gap, skip0 _ _ gap,
    StackReads.foreign away, canary, tls, true_and, BitVec.sub_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl,
    by simp [calleeSaved, put_apply], dst, rfl, rfl, ?_⟩
  have own : (obj, 32) ∈ [(sp + 18446744073709502456#64, 49160 + 24), (obj, 32)] := by simp
  have one (v : Word) (heap : Memory) (o : Nat) (fit : o + 8 ≤ 32) :
      Changes [(sp + 18446744073709502456#64, 49160 + 24), (obj, 32)] heap
        (storeLE 8 heap (obj + BitVec.ofNat 64 o) v) := .store own fit rfl _ _
  have start : Changes [(sp + 18446744073709502456#64, 49160 + 24), (obj, 32)] m
      (storeLE 8 m (sp + 8#64) guard) :=
    (StackBlock.spotStore (os := [ctorZone]) (r := ctorZone) (by simp) (by decide) m guard).mono
      (by simp [spots])
  have zero := one 0#64 (storeLE 8 m (sp + 8#64) guard) 0 (by decide)
  rw [show obj + BitVec.ofNat 64 0 = obj from BitVec.add_zero obj] at zero
  exact (((start.trans zero).trans (one 0#64 _ 8 (by decide))).trans
    (one 0#64 _ 16 (by decide))).trans (one 0#64 _ 24 (by decide))

/-- From its entry to its return, the x86-64 constructor copies the key. -/
theorem construct (cover : lib.Covers (library p encode)) (q : CtorRequest p sp s obj src) :
    Served p lib (CtorReply sp s obj src) s := by
  have start : s = ⟨ctorBase, s.regs, s.flags, s.mem, s.fsBase⟩ := by
    obtain ⟨pc, regs, flags, mem, seg⟩ := s
    obtain rfl : pc = ctorBase := q.pc
    rfl
  have spot {a : Word} {n : Nat} (h : Away (zone 32) sp a n) (o : Word) (k : Nat)
      (fit : StackBlock.Within (zone 32) [(o, k)]) : DisjointRead (sp + o) k a n :=
    h.clear fit (sp + o, k) (by simp [spots])
  have guardAway : DisjointRead (sp - BitVec.ofNat 64 49160) 49184 (s.fsBase + 40#64) 8 := by
    rw [show sp - BitVec.ofNat 64 49160 = sp + low.1 from low_eq sp]
    exact q.globals.guard.2
  obtain ⟨-, u, path, pc, tls, top, kept, a7, a6, a2, delta⟩ := body (f := s.flags) q.text q.room
    q.top q.objArg q.lenArg q.globals.guard.1 guardAway rfl q.write
    (spot q.area 8#64 8 (by decide)).flip q.guard
  rw [← start] at path
  have dir := path.direction.trans q.direction
  have own : ∀ r ∈ [(sp + low.1, low.2 + 24), (obj, 32)], UserSpan p.writable r.1 r.2 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨low_eq sp ▸ q.room.write, q.write⟩
  have linked : Linked p u.mem := q.globals.linked.after delta own
    ⟨List.forall_mem_cons.mpr ⟨q.globals.slot, q.avoid.slot⟩,
      List.forall_mem_cons.mpr ⟨q.globals.context, q.avoid.context⟩⟩
  have away {a : Word} {n : Nat} (block : DisjointRead (sp + low.1) (low.2 + 24) a n)
      (cell : DisjointRead obj 32 a n) : Clear [(sp + low.1, low.2 + 24), (obj, 32)] a n :=
    List.forall_mem_cons.mpr ⟨block, Clear.single cell⟩
  have link : readLE u.mem (sp + 24#64) 8 = readLE s.mem (sp + 24#64) 8 :=
    delta.read (away (DisjointRead.atOffsets sp (by decide))
      (spot q.area 24#64 8 (by decide)).flip)
  have bottom : sp + 24#64 - BitVec.ofNat 64 secpStack = sp + 18446744073709502488#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have source : argument u.mem src 32#64 = argument s.mem src 32#64 :=
    delta.argument (away (spot q.source.2 low.1 (low.2 + 24) (by decide)) q.apart)
  have entry : SysVEntry p secpStack u := by
    refine ⟨?_, ⟨?_, ?_⟩, dir, ?_, ?_⟩
    · rw [top, BitVec.toNat_add]
      have := q.room.aligned
      change (sp.toNat + 24) % 2 ^ 64 % 16 = 8
      omega
    · rw [top]; exact q.room.load _ _ (by decide)
    · rw [top, link]; exact q.link
    · rw [top, bottom]; exact q.room.load _ _ (by decide)
    · rw [top, bottom]; exact q.room.store _ _ (by decide)
  have size : (32 : Word).toNat = 32 := rfl
  refine .code path (serve cover entry linked (k := .move) pc ?_ ?_)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [a7, a2]; exact q.write
    · rw [ClearOfCall, top, bottom, a7, a2]
      exact spot q.area _ _ (by decide)
    · rw [a6, a2, q.srcArg]; exact q.source.1
    · rw [ClearOfCall, top, bottom, a6, a2, q.srcArg]
      exact spot q.source.2 _ _ (by decide)
  intro v back moved effect
  have same := effect.1
  rw [a7, a6, a2, q.srcArg] at same
  refine .done ⟨⟨?_, ?_, fun j mem => (back.kept j mem).trans (kept j mem),
    back.tls.trans tls, back.direction⟩, same.trans source, delta.trans ?_⟩
  · rw [back.pc, top, link, q.top]
  · rw [back.top, top, q.top]
  · have scratch : secpScratch u = (sp + 18446744073709502488#64, 49152) := by
      rw [secpScratch, top, bottom]
      rfl
    have : Changes ([(obj, 32)] ++ spots sp [(18446744073709502488#64, 49152)]) u.mem v.mem := by
      refine moved.mono ?_
      simp [Service.writes, scratch, a7, a2, spots]
    exact (StackBlock.spots_block (z := ctorZone) this (by decide)).mono (by simp)

end BtcLean.Impl.ISA.X86.XOnly
