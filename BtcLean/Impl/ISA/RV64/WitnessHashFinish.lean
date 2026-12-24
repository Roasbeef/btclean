import BtcLean.Impl.ISA.RV64.WitnessHashMessage

/-!
  # The double hash in RV64 SignatureHash

  After the last field SignatureHash clears the result buffer with
  memset and finalizes into it. It then resets the context, writes the
  32 bytes back and finalizes again. The pointer to the result is
  reloaded from its local slot.

  Checked claims:
  * The first Finalize stores SHA-256 of the message.
  * The second pass reads those 32 bytes and nothing else.
  * The result buffer holds the double SHA-256 of the message at the
    guard check.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp dst obj : Word} {m : Memory} {rs : List (Word × Nat)}
  {g : Nat → Word} {t : State} {bytes : List UInt8} {post : State → Prop}

/-- A stage is also a stage relative to its own memory. -/
theorem Point.rebase {off : Word} (h : Point sp m rs g off t) (qs : List (Word × Nat)) :
    Point sp t.mem qs g off t := ⟨h.pc, h.top, h.kept, Changes.refl⟩

/-- The registers after the result pointer is loaded into S0. -/
def holding (g : Nat → Word) (dst : Word) : Nat → Word := put g 8 dst

/-- The result pointer is loaded from local offset 56 and passed to
memset with a length of 32. -/
theorem clearSite (h : Point sp m rs g 1644#64 t) (env : Env p sp t.mem)
    (slot : readLE t.mem (sp + 56#64) 8 = dst) :
    CheckedArrives p t (fun u =>
      Call .fill sp (holding g dst) t.mem dst 1662#64 u ∧ u.regs 12 = 32#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace slot : readLE mem (sp + 56) 8 = dst := slot
  rv_window code ex
  simp only [top, slot]
  exact ⟨env.get (by decide), _, .refl,
    ⟨by dsimp only; decide, rfl, top, rfl, rfl, by rv_saved kept⟩, rfl⟩

/-- The first Finalize gets the result pointer. -/
theorem firstSite (h : Point sp m rs g 1662#64 t) (env : Env p sp t.mem)
    (ctx : g 18 = sp + ctxAt) (body : g 8 = dst) :
    CheckedArrives p t (fun u =>
      Call .finalize sp g t.mem (sp + ctxAt) 1670#64 u ∧ u.regs 11 = dst) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, (kept 18 (by decide)).trans ctx, by rv_saved kept⟩,
    (kept 8 (by decide)).trans body⟩

/-- The BIP143 path joins the shared tail and resets the context. -/
theorem resetSite (h : Point sp m rs g 1670#64 t) (env : Env p sp t.mem)
    (ctx : g 18 = sp + ctxAt) :
    CheckedArrives p t (fun u =>
      Call .reset sp g t.mem (sp + ctxAt) 772#64 u ∧ True) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  rv_window code ex
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, (kept 18 (by decide)).trans ctx, by rv_saved kept⟩,
    trivial⟩

/-- The second pass passes the 32 digest bytes to the reset context. -/
theorem digestSite (h : Point sp m rs g 772#64 t) (env : Env p sp t.mem)
    (result : t.regs 10 = obj) (body : g 8 = dst) :
    CheckedArrives p t (fun u =>
      Call .write sp g t.mem obj 782#64 u ∧ u.regs 11 = dst ∧ u.regs 12 = 32#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, result, by rv_saved kept⟩,
    (kept 8 (by decide)).trans body, rfl⟩

/-- The last Finalize overwrites the first digest. -/
theorem secondSite (h : Point sp m rs g 782#64 t) (env : Env p sp t.mem)
    (result : t.regs 10 = obj) (body : g 8 = dst) :
    CheckedArrives p t (fun u =>
      Call .finalize sp g t.mem obj 788#64 u ∧ u.regs 11 = dst) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, result, by rv_saved kept⟩,
    (kept 8 (by decide)).trans body⟩

/-- The ranges changed once the result is stored. -/
def storing (sp dst : Word) : List (Word × Nat) := (dst, 32) :: spots sp writing

/-- The writer facts when the result buffer may change too. -/
theorem Env.storer (env : Env p sp m) (write : Span p.writable dst 32) :
    Writer p sp ctxAt m (storing sp dst) := by
  have w := env.writer
  refine ⟨env, ?_, List.mem_cons_of_mem _ w.low, List.mem_cons_of_mem _ w.obj, w.slot, w.fits,
    w.apart⟩
  intro r mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact write
  · exact w.own r mem

/-- From the completed message to the guard check, the routine stores
the double SHA-256 of the message at the saved result pointer. -/
theorem hashed (env : Env p sp m) (h : At sp m g bytes 1644#64 t)
    (ctx : g 18 = sp + ctxAt) (slot : readLE m (sp + 56#64) 8 = dst)
    (write : Span p.writable dst 32) (dest : Foreign p sp dst 32)
    (next : ∀ v, Point sp m (storing sp dst) (holding g dst) 788#64 v →
      ShaReply.argument v.mem dst 32 = Sha256.sha256d bytes → Served p (library p) post v) :
    Served p (library p) post t := by
  have ctx' : holding g dst 18 = sp + ctxAt := ctx
  have clear := dest.2.clear (os := writing) (by decide)
  have obj := clear (sp + ctxAt, 104) (by simp [spots, writing])
  have low := clear (sp + below.1, below.2) (by simp [spots, writing])
  have wide {a b : Memory} (c : Changes (spots sp writing) a b) :
      Changes (storing sp dst) a b := c.mono fun _ mem => List.mem_cons_of_mem _ mem
  have env0 := env.within h.mem (by decide)
  have w0 := env0.storer write
  have slot0 : readLE t.mem (sp + 56#64) 8 = dst :=
    (h.mem.read (clearSpot sp 56#64 8 (by decide))).trans slot
  refine (h.toPoint.rebase (storing sp dst)).fill env0 w0.own w0.low
    (clearSite h.toPoint env0 slot0) Changes.refl (by simp [storing]) low (by decide)
    fun t0 h0 delta => ?_
  have data := h.data.changes delta (qs := _) (by
    intro r mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact w0.apart
    · obtain rfl := List.mem_singleton.mp mem
      exact obj.flip)
  have envF := env0.after h0.mem w0.own
  refine Stage.finalize (rs := storing sp dst) ⟨h0, data⟩ w0 (firstSite h0 envF ctx' rfl)
    Changes.refl (ts := []) (by simp) (by simp [Clear])
    (show (dst, 32) ∈ storing sp dst from List.mem_cons_self) obj low (by decide)
    fun t1 h1 d1 => ?_
  have env1 := env0.after h1.mem w0.own
  refine Point.reset (h1.rebase (spots sp writing)) env1.writer (resetSite h1 env1 ctx') (by decide)
    fun t2 h2 r2 => ?_
  have env2 := env1.within h2.mem (by decide)
  refine h2.write env1.writer (digestSite h2.toPoint env2 r2 rfl) Changes.refl
    (ts := []) (by simp) (by simp [Clear]) ((h2.mem.argument clear).trans d1) dest.1 obj low
    ?_ (by decide) fun t3 h3 r3 => ?_
  · simp [Sha256.sha256_length]
  have env3 := env1.within h3.mem (by decide)
  refine Stage.finalize (rs := storing sp dst) ⟨h3.toPoint.rebase _, h3.data⟩
    (env3.storer write) (secondSite h3.toPoint env3 r3 rfl) Changes.refl (ts := []) (by simp)
    (by simp [Clear]) (show (dst, 32) ∈ storing sp dst from List.mem_cons_self) obj low
    (by decide) fun t4 h4 d4 => ?_
  refine next t4 ⟨h4.pc, h4.top, h4.kept, ?_⟩ d4
  exact (((wide h.mem).trans h1.mem).trans (wide h3.mem)).trans h4.mem

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
