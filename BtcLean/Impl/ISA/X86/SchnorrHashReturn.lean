import BtcLean.Impl.ISA.X86.SchnorrHashStage
import BtcLean.Impl.ISA.X86.WitnessHashFinish

/-!
  # The return of x86-64 SignatureHashSchnorr

  The digest goes to a local buffer and then to the caller. Both exits
  check the stack guard and restore the caller's registers.

  Checked claims:
  * The result buffer receives the SHA-256 digest of the message.
  * The routine returns zero from the rejecting exit and the value of R15
    from the other one.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Serialize
open Core.Bip143 (fetch put32 put32_copy put32_changes)
open Eval.WitnessHash (below saved saved_all cleared cleared_changes codeAway)
open Hasher
open StackBlock (spots clearSpot)
open ShaReply (argument)
open CoreSha (library)
open VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs dst link guard : Word} {m l : Memory} {g r : Nat → Word}
  {rs : List (Word × Nat)} {t : State} {k : Nat} {post : State → Prop} {bytes : List UInt8}

/-- The digest buffer is cleared and passed to Finalize. -/
theorem finalSite (h : Point routine sp fs m rs g 772#64 t) (env : Env routine p sp t.mem)
    (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt) :
    CheckedArrives p t (fun u => Call routine .finalize sp fs g (cleared t.mem (sp + 112#64))
      (sp + ctxAt) 804#64 u ∧ u.regs 6 = sp + 112#64) := by
  x86_open h env t as r f mem top kept df change code ex
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  x86_block code
  simp only [top, zeroAdd, ctx]
  refine ⟨env.load 8#64 8 (by decide), ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  rw [top]
  refine ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, ?_, rfl, rfl, by x86_kept kept with []⟩, rfl⟩
  simp only [cleared, BitVec.add_assoc]
  rfl

/-- The digest is copied to the caller's buffer. The two vectors are
loaded one after the other. -/
theorem copySite (h : Point routine sp fs m rs g 804#64 t) (env : Env routine p sp t.mem)
    (to_ : readLE t.mem (sp + 16#64) 8 = dst) (own : UserSpan p.writable dst 32)
    (dest : Foreign routine p sp dst 32) :
    CheckedArrives p t (fun u => u.pc = here + 175#64 ∧ u.regs 4 = sp ∧ u.fsBase = fs ∧
      u.directionFlag = false ∧ (∀ j ∈ saved, u.regs j = g j) ∧
      u.mem = fetch t.mem dst (sp + 112#64)) := by
  x86_open h env t as r f mem top kept df change code ex
  replace to_ : readLE mem (sp + 16) 8 = dst := to_
  have a1 : BitVec.toNat (sp + 112) % 16 = 0 := env.vector 112#64 (by decide)
  have a2 : BitVec.toNat (sp + 128) % 16 = 0 := env.vector 128#64 (by decide)
  have safe := codeAway own ex
  have low : DisjointRead dst 8 here coreAMD64SignatureHashSchnorr.size :=
    fun j hj => (by decide : 8 ≤ 32).trans (safe j hj)
  have first : UserSpan p.writable dst 16 := by simpa using own.field 0 16 (by decide)
  have gap (o : Word) (fit : (o - 112#64).toNat + 8 ≤ 32) (v w : Word) :
      readLE (storeLE 8 (storeLE 8 mem dst v) (dst + 8#64) w) (sp + o) 8 =
        readLE mem (sp + o) 8 := by
    have all := (dest.2.clear (os := [(112#64, 32)]) (by decide) (sp + 112#64, 32)
      (by simp [spots])).flip
    have at_ := all.field (o - 112#64).toNat 8 fit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.add_comm 112#64,
      BitVec.sub_add_cancel] at at_
    have head : DisjointRead dst 8 (sp + o) 8 := fun j hj => (by decide : 8 ≤ 32).trans (at_ j hj)
    rw [(at_.storeField 8 8 (by decide)).read_store, head.read_store]
  x86_block code
  simp only [top, zeroAdd, VectorFrame.addZero, BitVec.reduceAdd, a1, ↓reduceIte, true_and, to_]
  refine ⟨env.load 16#64 8 (by decide), env.load 112#64 16 (by decide), ?_⟩
  simp (disch := decide) only [put_apply, ite_eq_right, ↓reduceIte]
  refine ⟨first, ?_⟩
  have a := (code.afterStore 8 (readLE mem (sp + 112#64) 8) low).afterStore 8
    (readLE mem (sp + 120#64) 8) (safe.storeField 8 8 (by decide))
  change CheckedArrives p ⟨here + 818#64, _, _, _, _⟩ _
  x86_block a
  simp only [top, zeroAdd, BitVec.reduceAdd, a2, ↓reduceIte, true_and]
  refine ⟨env.load 128#64 16 (by decide), ?_⟩
  have l1 := gap 128#64 (by decide) (readLE mem (sp + 112#64) 8) (readLE mem (sp + 120#64) 8)
  have l2 := gap 136#64 (by decide) (readLE mem (sp + 112#64) 8) (readLE mem (sp + 120#64) 8)
  replace l1 : readLE (storeLE 8 (storeLE 8 mem dst (readLE mem (sp + 112#64) 8)) (dst + 8#64)
    (readLE mem (sp + 120#64) 8)) (sp + 128) 8 = readLE mem (sp + 128#64) 8 := l1
  simp (disch := decide) only [put_apply, ite_eq_right, ↓reduceIte, l1, l2]
  refine ⟨own.field 16 16 (by decide), ?_⟩
  have b := (a.afterStore 8 (readLE mem (sp + 128#64) 8)
    (safe.storeField 16 8 (by decide))).afterStore 8 (readLE mem (sp + 136#64) 8)
      (safe.storeField 24 8 (by decide))
  change CheckedArrives p ⟨here + 831#64, _, _, _, _⟩ _
  x86_block b
  refine ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, df, by x86_kept kept with [], ?_⟩
  simp only [fetch, put32, BitVec.add_assoc, BitVec.reduceAdd]

/-- The epilogue returns the given value when the guard is intact. -/
private theorem leave (code : Mapped here coreAMD64SignatureHashSchnorr m)
    (ex : UserSpan p.executable here coreAMD64SignatureHashSchnorr.size) {f : Flags}
    (top : g 4 = sp) (read : UserSpan p.readable sp 432) (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 360) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 424) 8).toNat < 2 ^ 47) :
    Returns p ⟨here + 175, g, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 424) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp + 432 ∧
      t.regs 0 = resize false (g 15) ∧ t.regs 3 = readLE m (sp + 376) 8 ∧
      t.regs 5 = readLE m (sp + 384) 8 ∧ t.regs 12 = readLE m (sp + 392) 8 ∧
      t.regs 13 = readLE m (sp + 400) 8 ∧ t.regs 14 = readLE m (sp + 408) 8 ∧
      t.regs 15 = readLE m (sp + 416) 8 ∧ t.regs 48 = g 48) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable here coreAMD64SignatureHashSchnorr.size) := Need.some.mpr ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [top, BitVec.reduceAdd]
  iterate 7 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨valid, by repeat' constructor⟩

/-- The rejecting exit clears R15 before the common check. -/
private theorem rejecting (h : Point routine sp fs m rs g 172#64 t)
    (env : Env routine p sp t.mem) :
    CheckedArrives p t (fun u => Point routine sp fs m rs (put g 15 0) 175#64 u ∧
      u.mem = t.mem) := by
  x86_open h env t as r f mem top kept df change code ex
  x86_block code 175
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df, change⟩,
    rfl⟩

/-- The digest of the message reaches the result buffer. -/
theorem delivered (env : Env routine p sp m) (h : At sp fs m l g bytes k 772#64 t)
    (ctx : readLE l (sp + 8#64) 8 = sp + ctxAt) (dest : readLE m (sp + 16#64) 8 = dst)
    (own : UserSpan p.writable dst 32) (area : Foreign routine p sp dst 32)
    (next : ∀ u, Point routine sp fs m ((dst, 32) :: spots sp ((112#64, 32) :: working)) g
        175#64 u → argument u.mem dst 32#64 = Sha256.sha256 bytes → Served p (library p) post u) :
    Served p (library p) post t := by
  let os := (112#64, 32) :: working
  have inside : Within routine os := by decide
  have w : Writer routine p sp ctxAt m (spots sp os) :=
    env.writer inside (by simp [os, working, writing]) (by simp [os, working, writing]) (by decide)
      (by decide)
  have wide : Stage routine sp fs m (spots sp os) ctxAt g bytes 772#64 t :=
    ⟨⟨h.pc, h.top, h.kept, h.tls, h.direction,
      h.mem.mono fun r mem => List.mem_cons_of_mem _ mem⟩, h.data⟩
  refine wide.finalize w (dst := sp + 112#64)
    (finalSite wide.toPoint (h.live env) (h.slot.trans ctx))
    (cleared_changes t.mem (sp + 112#64)) (by simp [spots, os])
    (Clear.single (DisjointRead.atOffsets sp (by decide))) (by simp [spots, os])
    (DisjointRead.atOffsets sp (by decide)) (DisjointRead.atOffsets sp (by decide)) (by decide)
    fun t1 h1 d1 => ?_
  have slot : readLE t1.mem (sp + 16#64) 8 = dst :=
    (h1.mem.read (clearSpot sp 16#64 8 (by decide))).trans dest
  refine Served.block (copySite h1 (env.within h1.mem inside) slot own area) fun u hu => ?_
  obtain ⟨pc, top, tls, df, kept, mem⟩ := hu
  have last : Changes [(dst, 32)] t1.mem u.mem := by
    rw [mem]
    exact put32_changes _ _ _ _ _ _
  refine next u ⟨pc, top, kept, tls, df,
    (h1.mem.mono fun r mem => List.mem_cons_of_mem _ mem).trans (last.mono (by simp))⟩ ?_
  rw [mem]
  exact put32_copy.trans d1

/-- From the guard check the routine returns to the caller. -/
theorem finish (reject : Bool)
    (h : Point routine sp fs m rs g (if reject then 172#64 else 175#64) t)
    (env : Env routine p sp t.mem) (held : Kept t.mem sp guard r)
    (stack : UserSpan p.readable sp 432) (live : UserSpan p.readable (fs + 40#64) 8)
    (same : readLE t.mem (fs + 40#64) 8 = guard) (back : readLE t.mem (sp + 424#64) 8 = link)
    (user : link.toNat < 2 ^ 47) :
    ∃ u, CheckedTrace p t u ∧ u.pc = link ∧ u.mem = t.mem ∧ u.fsBase = fs ∧
      u.regs 4 = sp + 432#64 ∧ u.directionFlag = false ∧
      u.regs 0 = (if reject then 0 else resize false (g 15)) ∧ ∀ j ∈ saved, u.regs j = r j := by
  have start : ∃ v, CheckedTrace p t v ∧
      Point routine sp fs m rs (if reject then put g 15 0 else g) 175#64 v ∧ v.mem = t.mem := by
    cases reject
    · exact ⟨t, .refl, h, rfl⟩
    · obtain ⟨-, v, path, pt, mem⟩ := rejecting h env
      exact ⟨v, path, pt, mem⟩
  obtain ⟨v, path0, pt, mem⟩ := start
  rw [← mem] at env held same back ⊢
  obtain ⟨pc, q, f, heap, seg⟩ := v
  obtain ⟨at_, top, kept, tls, df, -⟩ := pt
  replace at_ : pc = here + 175 := at_
  subst at_
  replace tls : seg = fs := tls
  subst tls
  have guard_ : readLE heap (sp + 360) 8 = readLE heap (seg + 40) 8 := held.guard.trans same.symm
  have valid : (readLE heap (sp + 424) 8).toNat < 2 ^ 47 := back ▸ user
  obtain ⟨_, u, path, -, step, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ :=
    leave (f := f) env.text.1 env.text.2 top stack live guard_ valid
  have regs := held.regs
  simp only [table, List.forall_mem_cons] at regs
  obtain ⟨-, k3, k5, k12, k13, k14, k15, -⟩ := regs
  refine ⟨u, path0.trans (path.tail step), r1.trans back, r2, r3, r4, ?_, ?_,
    saved_all.mpr ⟨r6.trans k3, r7.trans k5, r8.trans k12, r9.trans k13, r10.trans k14,
      r11.trans k15⟩⟩
  · exact (congrArg (fun w : Word => w.getLsbD 0) r12).trans df
  · have last : q 15 = (if reject then put g 15 0 else g) 15 := kept 15 (by decide)
    refine (r5.trans (congrArg (resize false) last)).trans ?_
    cases reject <;> rfl

end BtcLean.Impl.ISA.X86.SchnorrHash
