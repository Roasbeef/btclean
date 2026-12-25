import BtcLean.Impl.ISA.Core.ControlBytes
import BtcLean.Impl.ISA.Core.Bip143.Blank
import BtcLean.Impl.ISA.StackNested
import BtcLean.Impl.ISA.X86.CoreTapBranchMain
import BtcLean.Impl.ISA.X86.CoreTapRootReply

/-!
  # x86-64 ComputeTaprootMerkleRoot

  Checked claims:
  * From its entry to its return the function computes the merkle root for
    the leaf hash and the path of the control block.
  * It changes only the result and its stack block.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapRoot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (merkleRootOfPath tapBranchHash)
open Core.Bip143 (fetch fetch_copy put32_changes)
open Core.ControlBytes (level path path_succ)
open CoreSha (library)
open Eval.WitnessHash (below)
open Hasher (ranges user Texts)
open ShaReply (argument)
open StackBlock (Foreign Nested Within spots clearSpot)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp dst control leaf : Word} {s : State} {k : Nat}
  {m heap : Memory} {t : State}

/-- The ranges of the stack block that change after the prologue. -/
abbrev work : List (Word × Nat) := [(18446744073709547336#64, 4280), (0#64, 32)]

private theorem inner {a : Word} {n : Nat} (h : Foreign (user p) block sp a n) :
    Hasher.Foreign routine p sp a n := by
  simpa using h.nested (y := routine.zone) (d := 0) (by decide)

/-- A caller range apart from the result survives. -/
private theorem away {a : Word} {n : Nat} (h : Foreign (user p) block sp a n)
    (gap : DisjointRead dst 32 a n) : Clear (ranges dst sp work) a n := fun q mem =>
  (List.mem_cons.mp mem).elim (fun eq => eq ▸ gap) (h.2.clear (by decide) q)

/-- A hash of the path is a caller range apart from the result. -/
private theorem Request.sibling (r : Request p sp s dst control leaf k) {j : Nat}
    (lt : j < k) : Foreign (user p) block sp (control + word (33 + 32 * j)) 32 ∧
      DisjointRead dst 32 (control + word (33 + 32 * j)) 32 :=
  ⟨r.controlArea.field _ 32 (by omega), r.apart.1.field _ 32 (by omega)⟩

/-- All changed ranges are writable. -/
private theorem Request.owned (r : Request p sp s dst control leaf k) :
    ∀ q ∈ ranges dst sp work, UserSpan p.writable q.1 q.2 := fun q mem =>
  (List.mem_cons.mp mem).elim (fun eq => eq ▸ r.write) (r.room.spots (by decide) q)

/-- The memory `m` is a possible one after the prologue. -/
private def Begun (sp : Word) (s : State) (m : Memory) : Prop :=
  Changes (spots sp [(0, 88)]) s.mem m ∧
    Slots m sp (saved s.regs (readLE s.mem (s.fsBase + 40#64) 8))

/-- What the function needs until its return. -/
private theorem Request.later (r : Request p sp s dst control leaf k) (first : Begun sp s m)
    (keep : Changes (ranges dst sp work) m heap) :
    Texts codes p heap ∧
      Slots heap sp (saved s.regs (readLE s.mem (s.fsBase + 40#64) 8)) ∧
      readLE heap (s.fsBase + 40#64) 8 = readLE s.mem (s.fsBase + 40#64) 8 ∧
      readLE heap (sp + 88#64) 8 = readLE s.mem (sp + 88#64) 8 ∧
      Core.Sha.Buffered heap CoreTapBranch.tagged (Core.Bip341.tagPrefix "TapBranch") ∧
      (∀ j < k, level heap control j = level s.mem control j) ∧
      Changes [(dst, 32), (sp + block.1, block.2)] s.mem heap := by
  obtain ⟨done, held⟩ := first
  have in0 : Within block [(0, 88)] := by decide
  have link : Clear (ranges dst sp work) (sp + 88#64) 8 := fun q mem =>
    (List.mem_cons.mp mem).elim (fun eq => eq ▸ r.apart.2.2.2.2) (clearSpot sp _ 8 (by decide) q)
  refine ⟨(r.texts.after done (r.room.spots (by decide))).after keep r.owned,
    held.changes keep (lo := 40#64) (n := 48)
      (CoreTap.slot (inner r.dest) _ _ (by decide) (by decide)) (by simp [saved]),
    (keep.read (away r.guard r.apart.2.2.1)).trans (r.guard.keep done in0),
    (keep.read link).trans (done.read (clearSpot sp _ 8 (by decide))),
    (r.tag.changes done (r.tagArea.2.clear in0)).changes keep
      (away r.tagArea r.apart.2.2.2.1), fun j lt => ?_, ?_⟩
  · obtain ⟨area, gap⟩ := r.sibling lt
    exact (keep.argument (away area gap)).trans (done.argument (area.2.clear in0))
  · have block_ {a b : Memory} {os : List (Word × Nat)}
        (h : Changes ([(dst, 32)] ++ spots sp os) a b) (fit : Within block os) :
        Changes ([(dst, 32)] ++ [(sp + block.1, block.2)]) a b := StackBlock.spots_block h fit
    exact (block_ (done.mono fun q mem => List.mem_cons_of_mem _ mem) in0).trans
      (block_ keep (by decide))

/-- The function itself is mapped. -/
private theorem text (h : Texts codes p heap) : Text p heap := h.routines _ List.mem_cons_self

private theorem Request.small_room (r : Request p sp s dst control leaf k) :
    StackRoom p 4104 88 8 sp := by
  simpa using r.room.nested (low := 4104) (part := 88) (over := 8) 0 (by decide) (by decide)
    (by decide)

/-- One pass of the loop hashes one more level into the result. -/
private theorem pass (sha : lib.Covers (library p)) (order : lib.Covers (Compare.library p))
    (r : Request p sp s dst control leaf k) (first : Begun sp s m) {j : Nat} (lt : j < k)
    (h : CallSite sp s.fsBase (loop s.regs sp dst control k j) (here + 112#64) t)
    (keep : Changes (ranges dst sp work) m t.mem) {hash : List UInt8}
    (now : argument t.mem dst 32#64 = hash) :
    Served p lib (fun v => CallSite sp s.fsBase (loop s.regs sp dst control k (j + 1))
      (here + if j + 1 = k then 165#64 else 112#64) v ∧
      Changes (ranges dst sp work) m v.mem ∧
      argument v.mem dst 32#64 = tapBranchHash hash (level s.mem control j)) t := by
  have room := r.small_room
  obtain ⟨texts0, -⟩ := r.later first keep
  obtain ⟨-, u, path, call, a7, a6, a2, a1, a8⟩ := turnSite (text texts0) room h
  obtain ⟨area, gap⟩ := r.sibling lt
  have zero : sp + 0#64 = sp := BitVec.add_zero sp
  have pushed : Changes (spots sp [(18446744073709551608#64, 8)]) t.mem u.mem := by
    rw [call.mem, linkSlot_eq]
    exact StackBlock.spotStore (r := (18446744073709551608#64, 8)) (by simp) (by decide) _ _
  have inside : Within block [(18446744073709551608#64, 8)] := by decide
  have keep1 : Changes (ranges dst sp work) m u.mem := keep.trans
    ((StackBlock.spots_cover (qs := work) pushed (by decide)).mono
      fun q mem => List.mem_cons_of_mem _ mem)
  obtain ⟨texts, -, -, -, tag, levels, -⟩ := r.later first keep1
  have fit : Nested block CoreTapBranch.routine.zone 18446744073709551440#64 := by decide
  have mine {a : Word} {n : Nat} (h : Foreign (user p) block sp a n) :
      DisjointRead sp 32 a n := by
    have := h.2.clear (os := [(0#64, 32)]) (by decide) (sp + 0#64, 32) (by simp [spots])
    rwa [zero] at this
  have back : sp + 18446744073709551440#64 + 168#64 = sp - 8 := by
    rw [linkSlot_eq, BitVec.add_assoc]
    rfl
  have request : CoreTap.Request CoreTapBranch.routine "TapBranch" CoreTapBranch.tagged p
      (sp + 18446744073709551440#64) u sp := by
    refine {
      pc := call.pc
      top := call.top.trans back.symm
      direction := path.direction.trans h.direction
      texts := texts.part (by simp)
      room := r.room.nested _ (by decide) (by decide) (by decide)
      link := ?_
      destArg := a7
      tagArea := r.tagArea.nested fit
      tag := tag
      guard := call.tls ▸ r.guard.nested fit
      write := r.room.storeTop _ (by decide)
      dest := ⟨r.room.loadTop _ (by decide), ?_⟩
      apart := ⟨call.tls ▸ mine r.guard, ?_⟩ }
    · have := call.link
      rw [call.top, ← back] at this
      rw [show readLE u.mem (sp + 18446744073709551440#64 +
        BitVec.ofNat 64 (CoreTap.frame CoreTapBranch.routine)) 8 = here + 141#64 from this]
      decide
    · unfold StackBlock.Away
      rw [BitVec.add_assoc]
      have := DisjointRead.atOffsets (count := 32) (width := CoreTapBranch.routine.zone.2)
        (dst := 18446744073709551440#64 + CoreTapBranch.routine.zone.1) (src := 0#64) sp (by decide)
      rwa [zero] at this
    · have := DisjointRead.atOffsets (count := 8) (width := 32) (dst := 0#64)
        (src := 18446744073709551608#64) sp (by decide)
      rw [zero, ← linkSlot_eq, ← back] at this
      exact this
  refine .code path ((CoreTapBranch.computeTapbranchHash sha order request
    (texts.routines (Compare.base, _)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    a6 a2 a1 a8 (r.dest.nested fit) (area.nested fit) (mine r.dest) (mine area)).bind
    fun v reply => ?_)
  have site := call.returned ⟨reply.site.pc, reply.site.top, reply.site.kept, reply.site.tls,
    reply.site.direction⟩
  have keep2 : Changes (ranges dst sp work) m v.mem := by
    refine keep1.trans ((StackBlock.spots_cover (qs := work)
      (os := [(0#64, 32), (18446744073709547336#64, 4272)]) ?_ (by decide)).mono
        fun q mem => List.mem_cons_of_mem _ mem)
    refine reply.mem.mono fun q mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact List.mem_map.mpr ⟨(0#64, 32), by simp, by rw [zero]⟩
    · exact List.mem_map.mpr ⟨(18446744073709547336#64, 4272), by simp, by
        rw [BitVec.add_assoc]; rfl⟩
  obtain ⟨texts2, -⟩ := r.later first keep2
  refine Served.block (copySite (text texts2) room site r.small lt r.write (inner r.dest))
    fun w ⟨mem, at_⟩ => .done ⟨at_, ?_, ?_⟩
  · rw [mem]
    exact keep2.trans ((put32_changes _ _ _ _ _ _).mono (by simp))
  · have before : argument u.mem dst 32#64 = argument t.mem dst 32#64 :=
      pushed.argument (r.dest.2.clear inside)
    rw [mem, fetch_copy, reply.stored, before, now, ← levels j lt]
    rfl

/-- The loop hashes the remaining levels. -/
private theorem rounds (sha : lib.Covers (library p)) (order : lib.Covers (Compare.library p))
    (r : Request p sp s dst control leaf k) (begun : Begun sp s m) (first : List UInt8) :
    ∀ (n j : Nat), j + n + 1 = k → ∀ {t : State},
      CallSite sp s.fsBase (loop s.regs sp dst control k j) (here + 112#64) t →
      Changes (ranges dst sp work) m t.mem →
      argument t.mem dst 32#64 = merkleRootOfPath first (path s.mem control j) →
      Served p lib (fun v => CallSite sp s.fsBase (loop s.regs sp dst control k k)
        (here + 165#64) v ∧ Changes (ranges dst sp work) m v.mem ∧
        argument v.mem dst 32#64 = merkleRootOfPath first (path s.mem control k)) t := by
  intro n
  induction n with
  | zero =>
    intro j eq t at_ keep now
    refine (pass sha order r begun (by omega) at_ keep now).bind fun v ⟨site, keep, hash⟩ => ?_
    rw [← path_succ] at hash
    obtain rfl : j + 1 = k := eq
    rw [ite_eq_left rfl] at site
    exact .done ⟨site, keep, hash⟩
  | succ n ih =>
    intro j eq t at_ keep now
    refine (pass sha order r begun (by omega) at_ keep now).bind fun v ⟨site, keep, hash⟩ => ?_
    rw [← path_succ] at hash
    rw [ite_eq_right (by omega)] at site
    exact ih (j + 1) (by omega) site keep hash

/-- From its entry to its return, x86-64 ComputeTaprootMerkleRoot computes
the merkle root for the leaf hash and the path of the control block. -/
theorem computeTaprootMerkleRoot (sha : lib.Covers (library p))
    (order : lib.Covers (Compare.library p)) (r : Request p sp s dst control leaf k) :
    Served p lib (Reply sp s dst
      (merkleRootOfPath (argument s.mem leaf 32#64) (path s.mem control k))) s := by
  have start : s = ⟨here, s.regs, s.flags, s.mem, s.fsBase⟩ := by
    obtain ⟨pc, regs, flags, mem, seg⟩ := s
    obtain rfl : pc = here := r.pc
    rfl
  have room := r.small_room
  have in0 : Within block [(0, 88)] := by decide
  obtain ⟨-, u, path1, pc1, top1, kept1, tls1, a7, a6, a1, a2, done, held⟩ :=
    enter (f := s.flags) (fs := s.fsBase) (text r.texts) room r.top (inner r.guard) r.lenArg
      r.small
  rw [← start] at path1
  have begun : Begun sp s u.mem := ⟨done, held⟩
  obtain ⟨texts1, -⟩ := r.later begun Changes.refl
  refine .code path1 (Served.block (headSite (text texts1)
    ⟨pc1, top1, kept1, tls1, path1.direction.trans r.direction⟩ r.small (a7.trans r.destArg)
    (a6.trans r.controlArg) (a1.trans r.leafArg) a2 r.leafArea.1 r.write) fun v ⟨mem, at_⟩ => ?_)
  have keep : Changes (ranges dst sp work) u.mem v.mem := by
    rw [mem]
    exact (put32_changes _ _ _ _ _ _).mono (by simp)
  have hash : argument v.mem dst 32#64 = argument s.mem leaf 32#64 := by
    rw [mem, fetch_copy]
    exact done.argument (r.leafArea.2.clear in0)
  have close {g : Nat → Word} {t : State} (h : CallSite sp s.fsBase g (here + 165#64) t)
      (keep : Changes (ranges dst sp work) u.mem t.mem) (to_ : g 5 = dst)
      (rest : g 14 = s.regs 14 ∧ g 15 = s.regs 15)
      (root : argument t.mem dst 32#64 =
        merkleRootOfPath (argument s.mem leaf 32#64) (path s.mem control k)) :
      Served p lib (Reply sp s dst
        (merkleRootOfPath (argument s.mem leaf 32#64) (path s.mem control k))) t := by
    obtain ⟨texts, held, same, link, -, -, whole⟩ := r.later begun keep
    obtain ⟨-, w, more, site, mem, res⟩ := finish (text texts) h room held r.guard.1 same link
      r.link to_ rest
    refine .code more (.done ⟨?_, res, mem ▸ root, mem ▸ whole⟩)
    rw [r.top, BitVec.add_assoc]
    exact site
  by_cases zero : k = 0
  · subst zero
    rw [ite_eq_left rfl] at at_
    exact close at_ keep rfl ⟨rfl, rfl⟩ (by rw [hash]; rfl)
  · rw [ite_eq_right zero] at at_
    exact (rounds sha order r begun (argument s.mem leaf 32#64) (k - 1) 0 (by omega) at_ keep
      (by rw [hash]; rfl)).bind fun x ⟨site, keep, root⟩ => close site keep rfl ⟨rfl, rfl⟩ root

end BtcLean.Impl.ISA.X86.CoreTapRoot
