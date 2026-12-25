import BtcLean.Impl.ISA.RV64.CoreLegacyTail
import BtcLean.Impl.ISA.RV64.WitnessHashFinish
import BtcLean.Impl.ISA.RV64.WitnessHashFramed

/-!
  # The end of the RV64 legacy signature hash

  The lock time and the hash type complete the message. The result buffer
  is cleared and then receives the double SHA-256.

  Checked claims:
  * The guard check is reached with the digest of the completed message in
    the result buffer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Serialize
open CoreSha (Service library saved)
open Core.Sha (Buffered)
open Eval.WitnessHash

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell guard script data tx gp tp dst : Word} {base m : Memory}
  {code : List UInt8} {ext : Bool} {body : TxBody} {i : Nat} {method : UInt8}
  {bytes : List UInt8} {t : State} {post : State → Prop} {g r regs : Nat → Word}
  {rs : List (Word × Nat)}

/-- The lock time is copied from transaction offset 52. -/
theorem lockSite (env : Env p sp m) (live : Rest sp tx gp tp i r)
    (read : DataAccess p.readable (tx + 52#64) 4) :
    CheckedArrives p ⟨here + 710, r, m⟩ (fun u =>
      Call .write sp u.regs (storeLE 4 m (sp + 136#64) (signed (readLE m (tx + 52#64) 4)))
        (sp + mainAt) 726#64 u ∧
      Rest sp tx gp tp i u.regs ∧ u.regs 11 = sp + 136#64 ∧ u.regs 12 = 4#64) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  have r21 := live.tx
  rv_steps 2 linked ex room [top, r20, r21]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
    live.same (by simp [put_apply]), rfl, rfl⟩

/-- The hash type is copied from its local. -/
theorem typeSite (env : Env p sp m) (live : Rest sp tx gp tp i r)
    (full : readLE m (sp + 48#64) 8 = fullWord method) :
    CheckedArrives p ⟨here + 726, r, m⟩ (fun u =>
      Call .write sp u.regs (storeLE 4 m (sp + 128#64) (fullWord method)) (sp + mainAt) 740#64 u ∧
      Rest sp tx gp tp i u.regs ∧ u.regs 11 = sp + 128#64 ∧ u.regs 12 = 4#64) := by
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  have top := live.top
  have r20 := live.hash
  rv_steps 2 linked ex room [top, r20, full]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, fun _ _ => rfl⟩,
    live.same (by simp [put_apply]), rfl, rfl⟩

/-- The result pointer is loaded and passed to memset. -/
theorem wipeSite (h : Point sp m rs g 740#64 t) (env : Env p sp t.mem)
    (slot : readLE t.mem (sp + 56#64) 8 = dst) :
    CheckedArrives p t (fun u =>
      Call .fill sp (holding g dst) t.mem dst 758#64 u ∧ u.regs 12 = 32#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have linked := env.text.1
  have ex := env.text.2
  have room := stackRoom env
  replace slot : readLE mem (sp + 56#64) 8 = dst := slot
  rv_steps 1 linked ex room [top, slot]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, top, rfl, rfl, by rv_saved kept⟩, rfl⟩

/-- The first Finalize gets the result pointer. -/
theorem closeSite (h : Point sp m rs g 758#64 t) (env : Env p sp t.mem)
    (ctx : g 20 = sp + mainAt) (body : g 8 = dst) :
    CheckedArrives p t (fun u =>
      Call .finalize sp g t.mem (sp + mainAt) 766#64 u ∧ u.regs 11 = dst) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have linked := env.text.1
  have ex := env.text.2
  rv_steps 1 linked ex linked []
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, (kept 20 (by decide)).trans ctx, by rv_saved kept⟩,
    (kept 8 (by decide)).trans body⟩

/-- The reset call after the first Finalize. -/
theorem againReset (h : Point sp m rs g 766#64 t) (env : Env p sp t.mem)
    (ctx : g 20 = sp + mainAt) :
    CheckedArrives p t (fun u => Call .reset sp g t.mem (sp + mainAt) 772#64 u ∧ True) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have linked := env.text.1
  have ex := env.text.2
  rv_steps 1 linked ex linked []
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, (kept 20 (by decide)).trans ctx, by rv_saved kept⟩,
    trivial⟩

/-- The ranges changed while the digest is stored. -/
def closing (sp dst : Word) : List (Word × Nat) := (dst, 32) :: spots sp quiet

/-- The writer facts while the digest is stored. -/
theorem closer (env : Env p sp m) (write : Span p.writable dst 32) :
    Writer p sp mainAt m (closing sp dst) := by
  have w := mainWriter env
  refine ⟨env, ?_, List.mem_cons_of_mem _ w.low, List.mem_cons_of_mem _ w.obj, w.slot, w.fits,
    w.apart⟩
  intro r mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact write
  · exact w.own r mem

/-- From the last output to the guard check the routine stores the double
SHA-256 of the completed message. -/
theorem trailer (sg : Signing p sp cell guard script data tx code ext body i method base)
    (held : Kept base sp guard regs) (type_ : regs 14 = fullWord method) (dest_ : regs 10 = dst)
    (h : Tail sp tx gp tp i base bytes 710 t) (room : bytes.length < 2 ^ 62)
    (write : Span p.writable dst 32) (dest : Foreign p sp dst 32)
    (next : ∀ v, v.pc = here + 788 → v.regs 2 = sp → v.regs 3 = gp → v.regs 4 = tp →
      Changes ((dst, 32) :: spots sp hot) base v.mem →
      ShaReply.argument v.mem dst 32 = Sha256.sha256d
        (bytes ++ Codec.encode body.lockTime ++ Codec.encode method.toUInt32) →
      Served p (library p) post v) : Served p (library p) post t := by
  have four (y : UInt32) : (Codec.encode y).length = 4 := rfl
  have full : readLE base (sp + 48#64) 8 = fullWord method :=
    (held.regs (48#64, 14) (by simp [table])).trans type_
  have slot : readLE base (sp + 56#64) 8 = dst :=
    (held.regs (56#64, 10) (by simp [table])).trans dest_
  have now := sg.after h.mem
  have run := lockSite now.env h.live
    (CoreSpend.field_access now.object.header.1 now.txEven 52#64 4 (by decide) (by decide))
  rw [← show t.pc = here + 710 from h.pc] at run
  refine h.copy (o := 136#64) sg.env run ((signed_low _).trans now.object.lockTime) (by omega)
    (by decide) fun t1 h1 => ?_
  have now := sg.after h1.mem
  have run := typeSite now.env h1.live ((h1.mem.read (clearSpot sp _ _ (by decide))).trans full)
  rw [← show t1.pc = here + 726 from h1.pc] at run
  refine h1.copy (o := 128#64) (x := method.toUInt32) sg.env run
    (by simp [fullWord]) (by rw [List.length_append, four]; omega) (by decide) fun t2 h2 => ?_
  have now := sg.after h2.mem
  have env0 := now.env
  have w0 := closer env0 write
  have clear : Clear (spots sp quiet) dst 32 := dest.2.clear (by decide)
  have obj : DisjointRead (sp + mainAt) 104 dst 32 :=
    clear (sp + mainAt, 104) (by simp [spots, quiet])
  have low : DisjointRead (sp + below.1) 4096 dst 32 :=
    clear (sp + below.1, below.2) (by simp [spots, quiet])
  have out : (dst, 32) ∈ closing sp dst := List.mem_cons_self
  have ctx : holding t2.regs dst 20 = sp + mainAt := h2.live.hash
  have pt : Point sp t2.mem (closing sp dst) t2.regs 740#64 t2 :=
    ⟨h2.pc, h2.live.top, fun _ _ => rfl, .refl⟩
  refine pt.fill env0 w0.own w0.low
    (wipeSite pt env0 ((h2.mem.read (clearSpot sp _ _ (by decide))).trans slot)) Changes.refl
    (by simp [closing]) low (by decide) fun t3 h3 delta => ?_
  have data := h2.data.changes delta (qs := _) (by
    intro r mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact w0.apart
    · obtain rfl := List.mem_singleton.mp mem
      exact obj.flip)
  have envF := env0.after h3.mem w0.own
  refine Stage.finalize (rs := closing sp dst) ⟨h3, data⟩ w0 (closeSite h3 envF ctx rfl)
    Changes.refl (ts := []) (by simp) (by simp [Clear]) out obj low (by decide)
    fun t4 h4 d4 => ?_
  have env1 := env0.after h4.mem w0.own
  refine Point.reset (h4.rebase (spots sp quiet)) (mainWriter env1) (againReset h4 env1 ctx)
    (by decide) fun t5 h5 r5 => ?_
  have env2 := env1.within h5.mem (by decide)
  refine h5.write (mainWriter env1) (digestSite h5.toPoint env2 r5 rfl) Changes.refl
    (ts := []) (by simp) (by simp [Clear]) ((h5.mem.argument clear).trans d4) dest.1 obj low
    ?_ (by decide) fun t6 h6 r6 => ?_
  · simp [Sha256.sha256_length]
  have env3 := env1.within h6.mem (by decide)
  refine Stage.finalize (rs := closing sp dst) ⟨h6.toPoint.rebase _, h6.data⟩
    (closer env3 write) (secondSite h6.toPoint env3 r6 rfl) Changes.refl (ts := []) (by simp)
    (by simp [Clear]) out obj low (by decide) fun t7 h7 d7 => ?_
  have wide {a b : Memory} (c : Changes (closing sp dst) a b) :
      Changes ((dst, 32) :: spots sp hot) a b := by
    refine c.mono fun q mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact List.mem_cons_self
    · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨o, (by decide : ∀ q ∈ quiet, q ∈ hot) o own, rfl⟩)
  have near {a b : Memory} (c : Changes (spots sp quiet) a b) : Changes (closing sp dst) a b :=
    c.mono fun _ mem => List.mem_cons_of_mem _ mem
  refine next t7 h7.pc h7.top ((h7.kept 3 (by decide)).trans h2.live.gp)
    ((h7.kept 4 (by decide)).trans h2.live.tp) ?_ d7
  exact ((h2.mem.mono fun _ mem => List.mem_cons_of_mem _ mem).trans (wide h4.mem)).trans
    ((wide (near h6.mem)).trans (wide h7.mem))

end BtcLean.Impl.ISA.RV64.CoreLegacy
