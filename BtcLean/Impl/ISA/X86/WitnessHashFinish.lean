import BtcLean.Impl.ISA.X86.WitnessHashMessage

/-!
  # The double hash in x86-64 SignatureHash

  After the last field SignatureHash clears the result buffer and
  finalizes into it. It then resets the context, writes the 32 bytes
  back and finalizes again. The pointer to the result is reloaded from
  its local slot.

  Checked claims:
  * The first Finalize stores SHA-256 of the message.
  * The second pass reads those 32 bytes and nothing else.
  * The result buffer holds the double SHA-256 of the message at the
    guard check.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Service library)
open Core.Sha (Buffered)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs ctx off back dst : Word} {m tmp : Memory}
  {rs ts : List (Word × Nat)} {g g' : Nat → Word} {t : State} {bytes : List UInt8}
  {post : State → Prop}

/-- Finalize stores the SHA-256 digest of the message at its destination. -/
theorem Stage.finalize (h : Stage sp fs m rs ctx g bytes off t) (w : Writer p sp ctx m rs)
    (run : CheckedArrives p t (fun u => Call .finalize sp fs g' tmp ctx back u ∧
      u.regs 6 = dst))
    (temps : Changes ts t.mem tmp) (sub : ∀ r ∈ ts, r ∈ rs) (gap : Clear ts ctx 104)
    (out : (dst, 32) ∈ rs) (apart : DisjointRead ctx 104 dst 32)
    (low : DisjointRead (sp + below.1) 4104 dst 32)
    (user : (here + back).toNat < 2 ^ 47)
    (next : ∀ v, Point sp fs m rs g' back v →
      ShaReply.argument v.mem dst 32 = Sha256.sha256 bytes → Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.toPoint.serve w.env w.own w.low run (temps.mono sub) w.usable user
    (fun u call more => ?_) (fun u call more => ?_) (fun u v call more _ effect pt => ?_)
  · change UserSpan p.writable (u.regs 6) 32 ∧ DisjointRead (u.regs 7) 104 (u.regs 6) 32 ∧
      CoreSha.Below u (u.regs 6) 32
    rw [more, call.obj]
    exact ⟨w.own _ out, apart, below_gap call low⟩
  · intro r mem
    change r ∈ [(u.regs 4 - 4096, 4096), (u.regs 7, 104), (u.regs 6, 32)] at mem
    rw [call.top, below_eq, call.obj, more] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact .inr rfl
    · exact .inl w.obj
    · exact .inl out
  · have digest := effect bytes (entry_data h w call temps gap)
    rw [more] at digest
    exact next v pt digest

/-- Reset installs an empty message and returns its receiver. -/
theorem Point.reset (h : Point sp fs m rs g off t) (w : Writer p sp ctx m rs)
    (run : CheckedArrives p t (fun u => Call .reset sp fs g' t.mem ctx back u ∧ True))
    (user : (here + back).toNat < 2 ^ 47)
    (next : ∀ v, Stage sp fs m rs ctx g' [] back v → v.regs 0 = ctx →
      Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.serve w.env w.own w.low run Changes.refl w.usable user
    (fun _ _ _ => trivial) (fun u call _ => writes_in call (by decide) w.obj)
    (fun u v call _ _ effect pt => ?_)
  obtain ⟨data, result⟩ := effect
  rw [call.obj] at data result
  exact next v ⟨pt, data⟩ result

/-- The constructor installs an empty message. -/
theorem Point.construct (h : Point sp fs m rs g off t) (w : Writer p sp ctx m rs)
    (run : CheckedArrives p t (fun u => Call .construct sp fs g' tmp ctx back u ∧ True))
    (temps : Changes rs t.mem tmp)
    (user : (here + back).toNat < 2 ^ 47)
    (next : ∀ v, Stage sp fs m rs ctx g' [] back v → Served p (library p) post v) :
    Served p (library p) post t := by
  refine h.serve w.env w.own w.low run temps w.usable user
    (fun _ _ _ => trivial) (fun u call _ => writes_in call (by decide) w.obj)
    (fun u v call _ _ effect pt => ?_)
  have data : Buffered v.mem (u.regs 7) [] := effect
  rw [call.obj] at data
  exact next v ⟨pt, data⟩

/-- A stage is also a stage relative to its own memory. -/
theorem Point.rebase (h : Point sp fs m rs g off t) (qs : List (Word × Nat)) :
    Point sp fs t.mem qs g off t :=
  ⟨h.pc, h.top, h.kept, h.tls, h.direction, Changes.refl⟩

private theorem finalizeUser : coreAMD64Sha256FinalizeBase.toNat < 2 ^ 47 := by decide

private theorem resetUser : coreAMD64Sha256ResetBase.toNat < 2 ^ 47 := by decide

/-- The registers after the result pointer is loaded into RBX. -/
def holding (g : Nat → Word) (dst : Word) : Nat → Word := fun j => if j = 3 then dst else g j

/-- The four words cleared at the destination. -/
def cleared (m : Memory) (dst : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m dst 0) (dst + 8) 0) (dst + 16) 0) (dst + 24) 0

/-- Clearing changes only the destination. -/
theorem cleared_changes (m : Memory) (dst : Word) : Changes [(dst, 32)] m (cleared m dst) := by
  have mem : (dst, 32) ∈ [(dst, 32)] := by simp
  unfold cleared
  exact (((Changes.store (off := 0) mem (by decide) (by simp) _ _).trans
    (Changes.store (off := 8) mem (by decide) rfl _ _)).trans
    (Changes.store (off := 16) mem (by decide) rfl _ _)).trans
    (Changes.store (off := 24) mem (by decide) rfl _ _)

/-- The first Finalize gets the result pointer from local offset 48,
after the 32 bytes there have been cleared. -/
theorem firstSite (h : Point sp fs m rs g 1849#64 t) (env : Env p sp t.mem)
    (ctx : g 5 = sp + ctxAt) (slot : readLE t.mem (sp + 48#64) 8 = dst)
    (write : UserSpan p.writable dst 32) :
    CheckedArrives p t (fun u =>
      Call .finalize sp fs (holding g dst) (cleared t.mem dst) (sp + ctxAt) 1876#64 u ∧
        u.regs 6 = dst) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  replace slot : readLE mem (sp + 48) 8 = dst := slot
  have safe := codeAway write ex
  have first : UserSpan p.writable dst 16 := by simpa using write.field 0 16 (by decide)
  have low : DisjointRead dst 8 here coreAMD64SignatureHash.size :=
    fun j hj => (by decide : 8 ≤ 32).trans (safe j hj)
  x86_block code
  simp only [top, slot, zeroAdd, addZero]
  refine ⟨env.load 48#64 8 (by decide), first, ?_⟩
  have a := (code.afterStore 8 0 low).afterStore 8 0 (safe.storeField 8 8 (by decide))
  x86_block a
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨write.field 16 16 (by decide), ?_⟩
  have b := (a.afterStore 8 0 (safe.storeField 16 8 (by decide))).afterStore 8 0
    (safe.storeField 24 8 (by decide))
  x86_block b
  simp only [top, BitVec.reduceAdd]
  exact ⟨env.push, finalizeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
    saved_all.mpr ⟨rfl, k5, k12, k13, k14, k15⟩⟩, rfl⟩

/-- The BIP143 path joins the shared tail and resets the context. -/
theorem resetSite (h : Point sp fs m rs g 1876#64 t) (env : Env p sp t.mem)
    (ctx : g 5 = sp + ctxAt) :
    CheckedArrives p t (fun u =>
      Call .reset sp fs g t.mem (sp + ctxAt) 1080#64 u ∧ True) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  x86_block code
  x86_block code
  simp only [top]
  exact ⟨env.push, resetUser, _, .refl, ⟨rfl, rfl, rfl, rfl, k5.trans ctx,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩⟩

/-- The second pass passes the 32 digest bytes to the reset context. -/
theorem digestSite {obj : Word} (h : Point sp fs m rs g 1080#64 t) (env : Env p sp t.mem)
    (rax : t.regs 0 = obj) (body : g 3 = dst) :
    CheckedArrives p t (fun u =>
      Call .write sp fs g t.mem obj 1096#64 u ∧ u.regs 6 = dst ∧ u.regs 2 = 32#64) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  x86_block code
  simp only [top]
  exact ⟨env.push, writeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, rax,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, k3.trans body, rfl⟩

/-- The last Finalize overwrites the first digest. -/
theorem secondSite {obj : Word} (h : Point sp fs m rs g 1096#64 t) (env : Env p sp t.mem)
    (rax : t.regs 0 = obj) (body : g 3 = dst) :
    CheckedArrives p t (fun u =>
      Call .finalize sp fs g t.mem obj 1107#64 u ∧ u.regs 6 = dst) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have code : Mapped here coreAMD64SignatureHash mem := env.text.1
  have ex := env.text.2
  x86_block code
  simp only [top]
  exact ⟨env.push, finalizeUser, _, .refl, ⟨rfl, rfl, rfl, rfl, rax,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩, k3.trans body⟩

/-- The ranges changed once the result is stored. -/
def storing (sp dst : Word) : List (Word × Nat) := (dst, 32) :: spots sp writing

/-- The writer facts when the result buffer may change too. -/
theorem Env.storer (env : Env p sp m) (write : UserSpan p.writable dst 32) :
    Writer p sp (sp + ctxAt) m (storing sp dst) := by
  have w := env.writer
  refine ⟨env, ?_, List.mem_cons_of_mem _ w.low, List.mem_cons_of_mem _ w.obj, w.usable⟩
  intro r mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact write
  · exact w.own r mem

/-- From the completed message to the guard check, the routine stores
the double SHA-256 of the message at the saved result pointer. -/
theorem hashed (env : Env p sp m) (h : At sp fs m g bytes 1849#64 t)
    (ctx : g 5 = sp + ctxAt) (slot : readLE m (sp + 48#64) 8 = dst)
    (write : UserSpan p.writable dst 32) (dest : Foreign p sp dst 32)
    (next : ∀ v, Point sp fs m (storing sp dst) (holding g dst) 1107#64 v →
      ShaReply.argument v.mem dst 32 = Sha256.sha256d bytes → Served p (library p) post v) :
    Served p (library p) post t := by
  have ctx' : holding g dst 5 = sp + ctxAt := ctx
  have clear := dest.2.clear (os := writing) (by decide)
  have obj := clear (sp + ctxAt, 104) (by simp [spots, writing])
  have low := clear (sp + below.1, below.2) (by simp [spots, writing])
  have wide {a b : Memory} (c : Changes (spots sp writing) a b) :
      Changes (storing sp dst) a b := c.mono fun _ mem => List.mem_cons_of_mem _ mem
  have over : Clear [(dst, 32)] (sp + ctxAt) 104 := Clear.single obj.flip
  have env0 := env.within h.mem (by decide)
  have slot0 : readLE t.mem (sp + 48#64) 8 = dst :=
    (h.mem.read (clearSpot sp 48#64 8 (by decide))).trans slot
  refine Stage.finalize (rs := storing sp dst) ⟨h.toPoint.rebase _, h.data⟩ (env0.storer write)
    (firstSite h.toPoint env0 ctx slot0 write) (cleared_changes _ _) (by simp [storing]) over
    (by simp [storing]) obj low (by decide) fun t1 h1 d1 => ?_
  have env1 := env0.after h1.mem (env0.storer write).own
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
  refine next t4 ⟨h4.pc, h4.top, h4.kept, h4.tls, h4.direction, ?_⟩ d4
  exact (((wide h.mem).trans h1.mem).trans (wide h3.mem)).trans h4.mem

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
