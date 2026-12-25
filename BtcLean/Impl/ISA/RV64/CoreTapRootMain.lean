import BtcLean.Impl.ISA.Core.ControlBytes
import BtcLean.Impl.ISA.RV64.CoreTapRootReply
import BtcLean.Impl.ISA.RV64.CoreTapRootSites

/-!
  # RV64 ComputeTaprootMerkleRoot

  Checked claims:
  * From its entry to its return the function computes the merkle root for a
    leaf hash and the path of a control block.
  * It changes only the result and its stack block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapRoot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (merkleRootOfPath tapBranchHash)
open Core.ControlBytes (level path path_succ)
open CoreSha (library saved)
open CoreTap (slot slots_clear)
open Eval.WitnessHash (below)
open Hasher
open ShaReply (argument)
open StackBlock (spots Nested clearSpot)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp cell dst control leaf : Word} {s : State} {k : Nat}

/-- The ranges of the stack block that change after the prologue. -/
abbrev work : List (Word × Nat) := [below, (18446744073709547312#64, 4304), (0#64, 32)]

/-- The memory after the prologue of this call. -/
abbrev begun (s : State) (sp cell : Word) : Memory :=
  framed s.mem sp (readLE s.mem cell 8) s.regs

private theorem inner {a : Word} {n : Nat} (h : StackBlock.Foreign p.readable block sp a n) :
    Foreign routine p sp a n := by
  simpa using h.nested (y := routine.zone) (d := 0) (by decide)

/-- A caller range apart from the result survives. -/
private theorem away {a : Word} {n : Nat} (h : StackBlock.Foreign p.readable block sp a n)
    (gap : DisjointRead dst 32 a n) : Clear (ranges dst sp work) a n := fun q mem =>
  (List.mem_cons.mp mem).elim (fun eq => eq ▸ gap) (h.2.clear (by decide) q)

/-- The bytes of the path. -/
private theorem Request.sibling (r : Request p sp cell s dst control leaf k) {j : Nat}
    (lt : j < k) : StackBlock.Foreign p.readable block sp (control + word (33 + 32 * j)) 32 ∧
      DisjointRead dst 32 (control + word (33 + 32 * j)) 32 :=
  ⟨r.controlArea.field _ 32 (by omega), r.apart.1.field _ 32 (by omega)⟩

/-- All changed ranges are writable. -/
private theorem Request.owned (r : Request p sp cell s dst control leaf k) :
    ∀ q ∈ ranges dst sp work, Span p.writable q.1 q.2 := fun q mem =>
  (List.mem_cons.mp mem).elim (fun eq => eq ▸ r.write) (r.room.own (by decide) q)

/-- What the function needs until its return. -/
private theorem Request.later (r : Request p sp cell s dst control leaf k) {m : Memory}
    (keep : Changes (ranges dst sp work) (begun s sp cell) m) :
    Texts codes p m ∧ Env routine p sp m ∧ Kept m sp (readLE s.mem cell 8) s.regs ∧
      readLE m cell 8 = readLE s.mem cell 8 ∧ readLE m 0xd04a98 8 = cell ∧
      Core.Sha.Buffered m CoreTapBranch.tagged (Core.Bip341.tagPrefix "TapBranch") ∧
      (∀ j < k, level m control j = level s.mem control j) ∧
      Changes [(dst, 32), (sp + block.1, block.2)] s.mem m := by
  have first := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have in0 : StackBlock.Within block [(0#64, 144)] := by decide
  have texts := (r.texts.after first (r.room.own in0)).after keep r.owned
  refine ⟨texts, by simpa using r.room.env (d := 0) texts routine (by simp) (by decide) (by decide),
    (framed_kept _ _ _ _).after keep (slots_clear (inner r.dest) (by decide) (by decide)),
    (keep.read (away r.guard r.apart.2.2.1)).trans (r.guard.keep first in0),
    (keep.read (away r.got r.apart.2.2.2.2)).trans ((r.got.keep first in0).trans r.gotEntry),
    (r.tag.changes first (r.tagArea.2.clear in0)).changes keep
      (away r.tagArea r.apart.2.2.2.1), fun j lt => ?_, ?_⟩
  · obtain ⟨area, gap⟩ := r.sibling lt
    exact (keep.argument (away area gap)).trans (first.argument (area.2.clear in0))
  · have block_ {a b : Memory} {os : List (Word × Nat)}
        (h : Changes ([(dst, 32)] ++ spots sp os) a b) (fit : StackBlock.Within block os) :
        Changes ([(dst, 32)] ++ [(sp + block.1, block.2)]) a b := StackBlock.spots_block h fit
    exact (block_ (first.mono fun q mem => List.mem_cons_of_mem _ mem) in0).trans
      (block_ keep (by decide))

/-- One pass of the loop hashes one more level into the result. -/
private theorem pass (sha : lib.Covers (library p)) (order : lib.Covers (Compare.library p))
    (r : Request p sp cell s dst control leaf k) {j : Nat} {u : State} (lt : j < k)
    (turn : Turn s.regs sp cell control k j u.mem u)
    (keep : Changes (ranges dst sp work) (begun s sp cell) u.mem) {hash : List UInt8}
    (now : argument u.mem dst 32#64 = hash) :
    Served p lib (fun v => Point routine sp (begun s sp cell) (ranges dst sp work)
      (loop s.regs sp cell control k (j + 1)) 148#64 v ∧
      argument v.mem dst 32#64 = tapBranchHash hash (level s.mem control j)) u := by
  obtain ⟨pc, -, ra, top, kept, a0, a1, a2, a3, a4⟩ := turn
  obtain ⟨texts, env, held, same, entry, tag, levels, -⟩ := r.later keep
  obtain ⟨area, gap⟩ := r.sibling lt
  have fit : Nested block CoreTapBranch.routine.zone 18446744073709551408#64 := by decide
  have zero : sp + 0#64 = sp := BitVec.add_zero sp
  have local_ : StackBlock.Within block [(0#64, 32)] := by decide
  have mine {a : Word} {n : Nat} (h : StackBlock.Foreign p.readable block sp a n) :
      DisjointRead sp 32 a n := by
    have := h.2.clear local_ (sp + 0#64, 32) (by simp [spots])
    rwa [zero] at this
  have call : CoreTap.Request CoreTapBranch.routine "TapBranch" CoreTapBranch.tagged p
      (sp + 18446744073709551408#64) cell u sp := by
    refine {
      pc := pc
      top := ?_
      env := r.room.env texts CoreTapBranch.routine (by simp) fit (by decide)
      link := by rw [ra]; decide
      destArg := a0
      tagArea := r.tagArea.nested fit
      tag := tag
      got := r.got.nested fit
      gotEntry := entry
      guard := r.guard.nested fit
      round := r.round
      write := ?_
      dest := ⟨?_, ?_⟩
      apart := mine r.guard }
    · rw [top, BitVec.add_assoc]; exact zero.symm
    · have := Room.part r.room.write (0#64) 32 (by decide)
      rwa [zero] at this
    · have := Room.part r.room.read (0#64) 32 (by decide)
      rwa [zero] at this
    · unfold StackBlock.Away
      rw [BitVec.add_assoc]
      have := DisjointRead.atOffsets (count := 32) (width := CoreTapBranch.routine.zone.2)
        (dst := 18446744073709551408#64 + CoreTapBranch.routine.zone.1) (src := 0#64) sp (by decide)
      rwa [zero] at this
  refine (CoreTapBranch.computeTapbranchHash sha order call
    (texts.routines (Compare.base, _)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (a1.trans r.destArg) a2 a3 a4 (r.dest.nested fit)
    (area.nested fit) (mine r.dest) (mine area)).bind fun v reply => ?_
  have delta : Changes (ranges dst sp work) u.mem v.mem := by
    refine reply.mem.mono fun q mem => List.mem_cons_of_mem _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact List.mem_map.mpr ⟨(0#64, 32), by simp, by rw [zero]⟩
    · exact List.mem_map.mpr ⟨(18446744073709547312#64, 4304), by simp, by
        rw [BitVec.add_assoc]; rfl⟩
  have pt : Point routine sp (begun s sp cell) (ranges dst sp work)
      (loop s.regs sp cell control k j) 128#64 v := ⟨reply.pc.trans ra, reply.top.trans top,
    fun i mem => (reply.kept i mem).trans (kept i mem), keep.trans delta⟩
  obtain ⟨-, env2, -⟩ := r.later pt.mem
  have low : DisjointRead (sp + below.1) 4096 dst 32 :=
    (r.dest.2.clear (os := [below]) (by decide)) (sp + below.1, below.2) (by simp [spots])
  have copied : Served p (library p) (fun w => Point routine sp (begun s sp cell)
      (ranges dst sp work) (loop s.regs sp cell control k (j + 1)) 148#64 w ∧
      argument w.mem dst 32#64 = tapBranchHash hash (level s.mem control j)) v := by
    refine pt.copy (dst := dst) (src := sp) (len := 32#64) (r.later Changes.refl).2.1 r.owned
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨below, by simp, rfl⟩))
      (r.destArg ▸ copySite pt env2) Changes.refl List.mem_cons_self
      (by have := env2.load (0#64) 32 (by decide); rwa [zero] at this) (mine r.dest).flip
      (by
        have := DisjointRead.atOffsets (count := 32) (width := 4096) (dst := below.1)
          (src := 0#64) sp (by decide)
        rwa [zero] at this) low (by decide) fun w hw same _ => .done ⟨hw, ?_⟩
    rw [same, reply.stored, ← now, ← levels j lt]
    rfl
  exact copied.widen sha

/-- The loop hashes the remaining levels. -/
private theorem rounds (sha : lib.Covers (library p)) (order : lib.Covers (Compare.library p))
    (r : Request p sp cell s dst control leaf k) (first : List UInt8) :
    ∀ (n j : Nat), j + n + 1 = k → ∀ {u : State}, Turn s.regs sp cell control k j u.mem u →
      Changes (ranges dst sp work) (begun s sp cell) u.mem →
      argument u.mem dst 32#64 = merkleRootOfPath first (path s.mem control j) →
      Served p lib (fun v => Point routine sp (begun s sp cell) (ranges dst sp work)
        (loop s.regs sp cell control k k) 152#64 v ∧
        argument v.mem dst 32#64 = merkleRootOfPath first (path s.mem control k)) u := by
  intro n
  induction n with
  | zero =>
    intro j eq u turn keep now
    refine (pass sha order r (by omega) turn keep now).bind fun v ⟨pt, hash⟩ => ?_
    rw [← path_succ] at hash
    refine Served.block (backSite pt (r.later pt.mem).2.1 r.small (by omega)) fun w ⟨mem, at_⟩ => ?_
    obtain rfl : j + 1 = k := eq
    rw [ite_eq_left rfl] at at_
    exact .done ⟨at_, mem ▸ hash⟩
  | succ n ih =>
    intro j eq u turn keep now
    refine (pass sha order r (by omega) turn keep now).bind fun v ⟨pt, hash⟩ => ?_
    rw [← path_succ] at hash
    refine Served.block (backSite pt (r.later pt.mem).2.1 r.small (by omega)) fun w ⟨mem, at_⟩ => ?_
    rw [ite_eq_right (by omega), ← mem] at at_
    rw [← mem] at hash
    exact ih (j + 1) (by omega) at_ (mem ▸ pt.mem) hash

/-- From its entry to its return, RV64 ComputeTaprootMerkleRoot computes the
merkle root for the leaf hash and the path of the control block. -/
theorem computeTaprootMerkleRoot (sha : lib.Covers (library p))
    (order : lib.Covers (Compare.library p)) (r : Request p sp cell s dst control leaf k) :
    Served p lib (Reply sp s dst
      (merkleRootOfPath (argument s.mem leaf 32#64) (path s.mem control k))) s := by
  have start : s = ⟨here, s.regs, s.mem⟩ := by
    obtain ⟨pc, regs, mem⟩ := s
    obtain rfl : pc = here := r.pc
    rfl
  have env0 : Env routine p sp s.mem := by
    simpa using r.room.env (d := 0) r.texts routine (by simp) (by decide) (by decide)
  have in0 : StackBlock.Within block [(0#64, 144)] := by decide
  have first := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  obtain ⟨-, env1, -⟩ := r.later Changes.refl
  obtain ⟨u, path1, call, b1, b2⟩ := enter env0 r.top r.lenArg r.small (inner r.got) r.gotEntry
    (inner r.guard) r.round
  rw [← start] at path1
  rw [r.destArg] at call
  rw [r.leafArg] at b1
  have low {a : Word} (h : StackBlock.Foreign p.readable block sp a 32) :
      DisjointRead (sp + below.1) 4096 a 32 :=
    (h.2.clear (os := [below]) (by decide)) (sp + below.1, below.2) (by simp [spots])
  have pt : Point routine sp (begun s sp cell) (ranges dst sp work)
      (early s.regs cell (word k)) (CoreSha.Service.copy.base - here) u :=
    ⟨by rw [call.pc, BitVec.add_comm, BitVec.sub_add_cancel], call.top, call.kept,
      by rw [call.mem]; exact Changes.refl⟩
  have copied : Served p (library p) (fun w => Point routine sp (begun s sp cell)
      (ranges dst sp work) (early s.regs cell (word k)) 80#64 w ∧
      argument w.mem dst 32#64 = argument s.mem leaf 32#64) u := by
    refine pt.copy (dst := dst) (src := leaf) (len := 32#64) env1 r.owned
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨below, by simp, rfl⟩))
      ⟨u, .refl, call.mem ▸ call, b1, b2⟩ Changes.refl List.mem_cons_self r.leafArea.1
      r.apart.2.1 (low r.leafArea) (low r.dest) (by decide) fun w hw same _ => .done ⟨hw, ?_⟩
    rw [same, call.mem]
    exact first.argument (r.leafArea.2.clear in0)
  refine .code path1 ((copied.widen sha).bind fun v ⟨hv, hash⟩ => ?_)
  obtain ⟨-, env2, held, -⟩ := r.later hv.mem
  have close {g : Nat → Word} {t : State}
      (h : Point routine sp (begun s sp cell) (ranges dst sp work) g 152#64 t)
      (global : g 20 = cell) (to_ : g 18 = dst)
      (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = s.regs j)
      (root : argument t.mem dst 32#64 =
        merkleRootOfPath (argument s.mem leaf 32#64) (path s.mem control k)) :
      Served p lib (Reply sp s dst
        (merkleRootOfPath (argument s.mem leaf 32#64) (path s.mem control k))) t := by
    obtain ⟨-, env, held, same, -, -, -, whole⟩ := r.later h.mem
    obtain ⟨w, more, pc, mem, top, res, kept⟩ := finish h env held global ⟨r.round, r.guard.1⟩
      same r.link to_ rest
    exact .code more (.done ⟨pc, top.trans r.top.symm, kept, res, mem ▸ root, mem ▸ whole⟩)
  refine Served.block (headSite hv env2 r.small ((hv.mem.read
    (slot (inner r.dest) (32#64) (by decide) (by decide))).trans
      ((framed_control _ _ _ _).trans r.controlArg))) fun w ⟨mem, at_⟩ => ?_
  by_cases zero : k = 0
  · subst zero
    rw [ite_eq_left rfl] at at_
    refine close at_ rfl r.destArg ?_ (by rw [mem, hash]; rfl)
    intro j _ no
    simp only [table, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at no
    simp [early, no]
  · rw [ite_eq_right zero, ← mem] at at_
    refine (rounds sha order r (argument s.mem leaf 32#64) (k - 1) 0 (by omega) at_
      (mem ▸ hv.mem) (by rw [mem, hash]; rfl)).bind fun x ⟨hx, root⟩ => ?_
    refine close hx rfl r.destArg ?_ root
    intro j _ no
    simp only [table, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at no
    simp [loop, no]

end BtcLean.Impl.ISA.RV64.CoreTapRoot
