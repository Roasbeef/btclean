import BtcLean.Impl.ISA.X86.LegacyHashOutputs
import BtcLean.Impl.ISA.X86.WitnessHashFinish

/-!
  # The end of the x86-64 legacy signature hash

  The lock time and the full hash type close the message. The routine
  then hashes it twice and stores the digest for its caller.

  Checked claims:
  * Both fields are written in the reference order.
  * The result pointer receives the double SHA-256 of the message.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyAny

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Serialize
open WitnessHash
open CoreSha (Service library)
open Core.Sha (Buffered)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs script tx dst off back o v : Word}
  {base : Memory} {data : Word} {code : List UInt8} {body : TxBody} {i : Nat}
  {method : UInt8} {bytes : List UInt8} {t u : State} {post : State → Prop}

/-- One 32-bit field of the trailer. -/
theorem Tail.copy (h : Tail sp fs base tx bytes off t) (env : Env p sp base)
    (run : CheckedArrives p t (fun u =>
      Call .write sp fs u.regs (storeLE 4 t.mem (sp + o) v) (sp + mainAt) back u ∧
      u.regs 13 = t.regs 13 ∧ u.regs 15 = t.regs 15 ∧ u.regs 6 = sp + o ∧ u.regs 2 = 4#64))
    {x : UInt32} (val : v.truncate 32 = x.toBitVec) (fits : bytes.length + 4 < 2 ^ 64)
    (user : (here + back).toNat < 2 ^ 47)
    (next : ∀ v, Tail sp fs base tx (bytes ++ Codec.encode x) back v →
      Served p (library p) post v)
    (room : (o - 128#64).toNat + 4 ≤ 48 := by decide)
    (span : (o - below.1).toNat + 4 ≤ 4896 := by decide)
    (gap : ∀ q ∈ [(o, 4)], ∀ i : Fin 104,
      q.2 ≤ (mainAt + BitVec.ofNat 64 i.val - q.1).toNat := by decide)
    (far : ∀ q ∈ quiet, ∀ i : Fin 4, q.2 ≤ (o + BitVec.ofNat 64 i.val - q.1).toNat := by decide) :
    Served p (library p) post t := by
  obtain ⟨-, u, path, call, r13, r15, r6, r2⟩ := run
  have temps : Changes (spots sp [(o, 4)]) t.mem (storeLE 4 t.mem (sp + o) v) :=
    spotStore (r := (o, 4)) (by simp) (by simp) _ _
  have total : Changes (spots sp hot) base (storeLE 4 t.mem (sp + o) v) :=
    h.point.mem.trans (spotStore (r := (128#64, 48)) (by simp [hot]) room _ _)
  refine .code path (serveWrite call (path.direction.trans h.point.direction)
    (env.within total (by decide)) user r6 r2 (h.data.changes temps (clearSpot sp mainAt 104 gap))
    (SerializerWord.read32 (v := x) ?_) (env.load o 4 span) (clearSpot sp o 4 far) fits
    fun w pt grown => ?_)
  · rw [Btcd.RiscV.readLE_store32]
    simpa using val
  · exact next w ⟨⟨pt.pc, pt.top, fun _ _ => rfl, pt.tls, pt.direction,
      total.trans (StackBlock.spots_cover pt.mem (by decide))⟩,
      ((pt.kept 13 (by decide)).trans r13).trans h.hash,
      ((pt.kept 15 (by decide)).trans r15).trans h.tx, grown⟩

/-- The lock time is copied from transaction offset 52. -/
theorem lockSite (h : Tail sp fs base tx bytes 981#64 t) (env : Env p sp t.mem)
    (read : UserSpan p.readable (tx + 52#64) 4) :
    CheckedArrives p t (fun u =>
      Call .write sp fs u.regs (storeLE 4 t.mem (sp + 136#64)
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (readLE t.mem (tx + 52#64) 4)))) (sp + mainAt)
        1013#64 u ∧
      u.regs 13 = t.regs 13 ∧ u.regs 15 = t.regs 15 ∧ u.regs 6 = sp + 136#64 ∧
      u.regs 2 = 4#64) := by
  obtain ⟨⟨pc, top, -, tls, df, change⟩, r13, r15, -⟩ := h
  obtain ⟨pc, r, f, mem, seg⟩ := t
  dsimp only at *
  subst pc tls
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  x86_walk linked ex room [top, r13, r15]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [link_eq], by rw [link_eq]; rfl, rfl,
    fun _ _ => rfl⟩, r13, r15, rfl, rfl⟩

/-- The hash type is copied from its local. -/
theorem typeSite (h : Tail sp fs base tx bytes 1013#64 t) (env : Env p sp t.mem)
    (full : readLE t.mem (sp + 44#64) 4 = method.toBitVec.zeroExtend 64) :
    CheckedArrives p t (fun u =>
      Call .write sp fs u.regs (storeLE 4 t.mem (sp + 128#64)
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (method.toBitVec.zeroExtend 64)))) (sp + mainAt)
        1045#64 u ∧
      u.regs 13 = t.regs 13 ∧ u.regs 15 = t.regs 15 ∧ u.regs 6 = sp + 128#64 ∧
      u.regs 2 = 4#64) := by
  obtain ⟨⟨pc, top, -, tls, df, change⟩, r13, r15, -⟩ := h
  obtain ⟨pc, r, f, mem, seg⟩ := t
  dsimp only at *
  subst pc tls
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  x86_walk linked ex room [top, r13, full]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [link_eq], by rw [link_eq]; rfl, rfl,
    fun _ _ => rfl⟩, r13, rfl, rfl, rfl⟩

/-- The first Finalize gets the saved result pointer after the 32 bytes
there have been cleared. -/
theorem closeSite {m : Memory} {rs : List (Word × Nat)} {g : Nat → Word}
    (h : Point sp fs m rs g 1045#64 t) (env : Env p sp t.mem)
    (hash : g 13 = sp + mainAt) (slot : readLE t.mem (sp + 48#64) 8 = dst)
    (write : UserSpan p.writable dst 32) :
    CheckedArrives p t (fun u =>
      Call .finalize sp fs (holding g dst) (cleared t.mem dst) (sp + mainAt) 1072#64 u ∧
        u.regs 6 = dst) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have r13 : r 13 = sp + mainAt := k13.trans hash
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  have w0 : UserSpan p.writable dst 16 := by simpa using write.field 0 16 (by decide)
  have w1 : UserSpan p.writable (dst + 16#64) 16 := write.field 16 16 (by decide)
  dsimp only at *
  x86_walk linked ex room [top, r13, slot]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [link_eq]; rfl,
    by rw [link_eq]; rfl, rfl, saved_all.mpr ⟨rfl, k5, k12, k13, k14, k15⟩⟩, rfl⟩

/-- The reset call after the first Finalize. -/
theorem againReset {m : Memory} {rs : List (Word × Nat)} {g : Nat → Word}
    (h : Point sp fs m rs g 1072#64 t) (env : Env p sp t.mem) (hash : g 13 = sp + mainAt) :
    CheckedArrives p t (fun u =>
      Call .reset sp fs g t.mem (sp + mainAt) 1080#64 u ∧ True) := by
  obtain ⟨pc, r, f, mem, seg⟩ := t
  obtain ⟨rfl, top, kept, rfl, -, -⟩ := h
  replace top : r 4 = sp := top
  obtain ⟨k3, k5, k12, k13, k14, k15⟩ := saved_all.mp kept
  have r13 : r 13 = sp + mainAt := k13.trans hash
  have linked := env.text.1
  have ex := env.text.2
  have room := Env.stackRoom env
  dsimp only at *
  x86_walk linked ex room [top, r13]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [link_eq], by rw [link_eq]; rfl, rfl,
    saved_all.mpr ⟨k3, k5, k12, k13, k14, k15⟩⟩⟩

/-- The ranges changed while the digest is stored. -/
def closing (sp dst : Word) : List (Word × Nat) := (dst, 32) :: spots sp quiet

/-- The writer facts for the hash context alone. -/
theorem quieter {m : Memory} (env : Env p sp m) :
    Writer p sp (sp + mainAt) m (spots sp quiet) := by
  refine ⟨env, ?_, by simp [spots, quiet], by simp [spots, quiet], mainReceiver env⟩
  intro r mem
  obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
  exact env.store q.1 q.2 ((by decide : Within quiet) q inside)

/-- The writer facts while the digest is stored. -/
theorem closer {m : Memory} (env : Env p sp m) (write : UserSpan p.writable dst 32) :
    Writer p sp (sp + mainAt) m (closing sp dst) := by
  refine ⟨env, ?_, by simp [closing, spots, quiet], by simp [closing, spots, quiet],
    mainReceiver env⟩
  intro r mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact write
  · obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
    exact env.store q.1 q.2 ((by decide : Within quiet) q inside)

/-- From the last output to the guard check the routine stores the double
SHA-256 of the completed message. -/
theorem trailer (sg : Signing p sp fs script data tx dst code body i method base)
    (h : Tail sp fs base tx bytes 981#64 t) (room : bytes.length < 2 ^ 62)
    (write : UserSpan p.writable dst 32) (dest : Foreign p sp dst 32)
    (next : ∀ v, Point sp fs base ((dst, 32) :: spots sp hot) v.regs 1107#64 v →
      ShaReply.argument v.mem dst 32 = Sha256.sha256d
        (bytes ++ Codec.encode body.lockTime ++ Codec.encode method.toUInt32) →
      Served p (library p) post v) : Served p (library p) post t := by
  have now := sg.after h.point.mem
  have four (y : UInt32) : (Codec.encode y).length = 4 := rfl
  refine h.copy sg.env (lockSite h now.env (now.object.header.field 52 4 (by decide)).1)
    ((narrow _).trans now.object.lockTime) (by omega) (by decide) fun t1 h1 => ?_
  have now := sg.after h1.point.mem
  refine h1.copy (x := method.toUInt32) sg.env (typeSite h1 now.env now.locals.full)
    (by simp) (by rw [List.length_append, four]; omega) (by decide) fun t2 h2 => ?_
  have now := sg.after h2.point.mem
  have env0 := now.env
  have w0 := closer env0 write
  have clear : Clear (spots sp quiet) dst 32 := dest.2.clear (by decide)
  have obj : DisjointRead (sp + mainAt) 104 dst 32 :=
    clear (sp + mainAt, 104) (by simp [spots, quiet])
  have low : DisjointRead (sp + below.1) 4104 dst 32 :=
    clear (sp + below.1, below.2) (by simp [spots, quiet])
  have out : (dst, 32) ∈ closing sp dst := List.mem_cons_self
  have over : Clear [(dst, 32)] (sp + mainAt) 104 := Clear.single obj.flip
  refine Stage.finalize (rs := closing sp dst) ⟨h2.point.rebase _, h2.data⟩ w0
    (closeSite h2.point env0 h2.hash now.locals.dest write) (cleared_changes _ _)
    (by simp [closing]) over out obj low (by decide) fun t3 h3 d3 => ?_
  have env1 := env0.after h3.mem w0.own
  refine Point.reset (h3.rebase (spots sp quiet)) (quieter env1) (againReset h3 env1 h2.hash)
    (by decide) fun t4 h4 r4 => ?_
  have env2 := env1.within h4.mem (by decide)
  refine h4.write (quieter env1) (digestSite h4.toPoint env2 r4 rfl) Changes.refl
    (ts := []) (by simp) (by simp [Clear]) ((h4.mem.argument clear).trans d3) dest.1 obj low
    ?_ (by decide) fun t5 h5 r5 => ?_
  · simp [Sha256.sha256_length]
  have env3 := env1.within h5.mem (by decide)
  refine Stage.finalize (rs := closing sp dst) ⟨h5.toPoint.rebase _, h5.data⟩
    (closer env3 write) (secondSite h5.toPoint env3 r5 rfl) Changes.refl (ts := []) (by simp)
    (by simp [Clear]) out obj low (by decide) fun t6 h6 d6 => ?_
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
  refine next t6 ⟨h6.pc, h6.top, fun _ _ => rfl, h6.tls, h6.direction, ?_⟩ d6
  exact ((h2.point.mem.mono fun _ mem => List.mem_cons_of_mem _ mem).trans (wide h3.mem)).trans
    ((wide (near h5.mem)).trans (wide h6.mem))

end BtcLean.Impl.ISA.X86.Eval.LegacyAny
