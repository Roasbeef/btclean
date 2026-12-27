import BtcLean.Impl.ISA.X86.SegwitAmount
import BtcLean.Impl.ISA.X86.SegwitSaved
import BtcLean.Impl.ISA.X86.SegwitStores

/-!
  # The first steps of the btcd BIP143 serializer on x86-64

  The serializer saves its arguments, allocates eight bytes of scratch, writes
  the version and allocates the zero hash. After that the state of a stage
  holds.

  Checked claims:
  * The message then has the four bytes of the version.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend (TxRead.body)
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z b c : Word}
  {depth e fee cost i : Nat} {I : Word → Prop} {start first m : Memory} {v : Args}
  {raw msg : List UInt8} {l : Fields} {s u : State} {post : State → Prop}

/-- The serializer asks for an object before the stage begins. -/
private theorem Seat.ask (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (env : Env p lib H depth I start e fee v raw i) (k : GoType)
    (asks : CheckedArrives p s (Asks k b sp g m)) (same : s.mem = m) (canonical : b.toNat < 2 ^ 47)
    (room : cost + H.charge k.size ≤ H.room first) (avoid : Avoids l [(0, 8)])
    (next : ∀ t q, Runs b sp g t → t.regs 0 = q → Own p H sp d depth I first q k.size t.mem →
      (∀ j, j < k.size → ¬H.live s.mem (q + word j)) → (∀ j, j < k.size → t.mem (q + word j) = 0) →
      H.Grown (H.charge k.size) s.mem t.mem →
      Seat p H sp g tab d depth I start first l (cost + H.charge k.size) msg t.mem →
      Served p lib post t) : Served p lib post s := by
  subst same
  refine .block asks fun u ⟨at_, arg⟩ => ?_
  exact h.make k env.makes env.deep env.object (env.types k) at_ arg canonical room avoid
    fun t q back at10 own free free' zero effect seat =>
      next t q back at10 ⟨own, h.sink.toGoOwned.miss free, free'⟩ free zero effect.grown seat

/-- The serializer runs from its entry to the first hash. -/
theorem Env.opening (env : Env p lib H depth I start e fee v raw i)
    (frame : GoFrame p H ⟨sp, depth, 208⟩ g I start s.mem) (run : Runs here (sp + 184) g s)
    (closure : s.regs 2 = c) (access : Span p.readable c 72 ∧ Span I c 72)
    (args : v.Captured start c)
    (sink : GoSink p H ⟨sp, depth, 208⟩ I (s.regs 3) [] s.mem)
    (table : writerAssert.Table p H s.mem (s.regs 0)) (cached : writerAssert.Cached p H s.mem)
    (room : H.charge 8 + H.charge 32 ≤ H.room s.mem)
    (next : ∀ t o z, t.regs 0 = z →
      Stage p H sp g (s.regs 0) (s.regs 3) depth I start s.mem o z (here + 199)
        (base (readLE s.mem (sp + 184) 8, s.regs 5) (s.regs 0) (s.regs 3) o z v)
        (H.charge 8 + H.charge 32) 4
        (Codec.encode (TxRead.body start v.tx).version) t → Served p lib post t) :
    Served p lib post s := by
  have first := (Seat.begin frame sink table cached).opened
    (link := (readLE s.mem (sp + 184) 8, s.regs 5)) (v := v) rfl
  have guard : (readLE s.mem (g + 16) 8).toNat < (sp + 128).toNat := by
    have bound := frame.bound
    have nest := env.nested
    have top := (frame.held.base frame.held.write).1
    dsimp only at bound top
    rw [frame.read frame.guard.2.2, BitVec.toNat_add]
    change _ < (sp.toNat + 128) % 2 ^ 64
    omega
  refine .block (from_pc run.pc (prologue (env.code.now frame) env.user env.code.1 frame env.push
    run.stack run.thread closure run.low run.high guard access
    (args.now access.2 frame))) fun t ⟨at_, t0⟩ => ?_
  have opened' := first.frame
  obtain ⟨m0, e0⟩ : ∃ m0, m0 = opened s.mem sp (s.regs 5) (s.regs 0) (s.regs 3) v := ⟨_, rfl⟩
  rw [← e0] at first at_
  refine first.make .eight env.makes env.deep env.object (env.types .eight) at_ t0 (by decide)
    (by change 0 + H.charge 8 ≤ _; omega) (of_decide_eq_true rfl)
    fun u o back a0 own' _ free' _ _ h => ?_
  have own : Own p H sp (s.regs 3) depth I s.mem o 8 u.mem :=
    ⟨own', first.sink.toGoOwned.miss (by assumption), free'⟩
  refine .block (saveScratch h env.code env.user back) fun w ⟨wr, w0, wm⟩ => ?_
  subst a0
  obtain ⟨m1, e1⟩ : ∃ m1, m1 = storeLE 8 u.mem (sp + 160) (u.regs 0) := ⟨_, rfl⟩
  rw [← e1] at wm
  have h1 := h.save (w := u.regs 0) (x := u.regs 0) 160 8 (of_decide_eq_true rfl) (by decide)
    (Scan.read_eight _ _ _)
  change Seat p H sp g _ _ depth I start _ _ _ _ (storeLE 8 u.mem (sp + 160) (u.regs 0)) at h1
  rw [← e1] at h1
  have own1 := own.after (stored h (off := 160) (by decide) e1)
  have field := env.header 0 4 (by decide)
  have whole := env.header 0 8 (by decide)
  rw [show v.tx + word 0 = v.tx from BitVec.add_zero _] at field whole
  have txAt : readLE m1 (sp + 104) 8 = v.tx := h1.holds (104, 8, v.tx) (by unfold saved; field_mem)
  rw [← wm] at h1 own1 txAt
  refine .block (storeVersion h1 env.code env.user wr txAt field.1
    (by rw [w0]; exact env.user.write (part own1.1.write))) fun x ⟨xr, x0, xm⟩ => ?_
  rw [w0] at x0 xm
  have writes : Changes [(u.regs 0, 8)] w.mem x.mem := by
    rw [xm]
    exact .store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _
  have e2 : GoEffect p writerAssert H sp [(u.regs 0, 8)] 0 w.mem x.mem :=
    own1.1.own (List.mem_singleton_self _) writes
  have h2 := h1.step (rs := []) e2 own1.2.2 own1.1 own1.2.1 (of_decide_eq_true rfl)
    (fun _ mem => by cases mem)
  have own2 := own1.after e2.grown
  have value : ShaReply.argument x.mem (u.regs 0) 4 =
      Codec.encode (TxRead.body start v.tx).version := by
    rw [xm]
    refine stored4 _ _ ?_
    rw [show readLE w.mem v.tx 4 = readLE start v.tx 4 from h1.frame.read field.2]
    change BitVec.truncate 32 (readLE start v.tx 4) = BitVec.truncate 32 (readLE start v.tx 8)
    simp only [readLE]
    bv_decide
  refine .block (sendVersion h2 env.code env.user env.push xr
    (h2.holds (192, 8, s.regs 0) (by unfold saved; field_mem))
    (h2.holds (200, 8, s.regs 3) (by unfold saved; field_mem)))
    fun y ⟨at_, sends⟩ => ?_
  rw [x0] at sends
  have half {P : Word → Prop} (span : Span P (u.regs 0) 8) : Span P (u.regs 0) 4 :=
    ⟨by have := span.1; omega, fun j hj => span.2 j (by omega)⟩
  refine h2.write (input := Codec.encode (TxRead.body start v.tx).version) (cap := 8) env.sha
    env.deep env.append at_ sends (by decide)
    ⟨show 4 ≤ 8 by decide, by decide⟩
    ⟨half own2.1.read, half own2.1.safe, half own2.1.off⟩
    (fun j hj => own2.2.1.flip j (Nat.lt_of_lt_of_le hj (show 4 ≤ 8 by decide))) value
    (show 0 + 4 < 2 ^ 61 by decide) (of_decide_eq_true rfl) fun w back effect h3 => ?_
  have own3 := own2.after effect.grown
  refine h3.ask env .hash (askZero h3 env.code env.user env.push back)
    rfl (by decide) (by change 0 + H.charge 8 + 0 + H.charge 32 ≤ _; omega) (of_decide_eq_true rfl)
    fun k z back a0 ownz free zero grown h4 => ?_
  have own4 := own3.after grown
  have stage : Stage p H sp g (s.regs 0) (s.regs 3) depth I start s.mem (u.regs 0) z (here + 191)
      ((160, 8, u.regs 0) :: saved (readLE s.mem (sp + 184) 8, s.regs 5) (s.regs 0) (s.regs 3) v)
      (H.charge 8 + H.charge 32)
      4 (Codec.encode (TxRead.body start v.tx).version) k := by
    refine ⟨back, ?_, show 4 ≤ 4 from le_rfl, own4, ownz, zero,
      (own3.1.miss free).flip⟩
    have cost : 0 + H.charge GoType.eight.size + 0 + H.charge GoType.hash.size =
        H.charge 8 + H.charge 32 := by
      change 0 + H.charge 8 + 0 + H.charge 32 = _
      omega
    rw [← cost]
    exact h4
  refine .block (saveZero stage.seat env.code env.user stage.run)
    fun j ⟨jr, j0, jm⟩ => next j (u.regs 0) z (j0.trans a0) ?_
  rw [a0] at jm
  have last := stage.put (t := j) (b := here + 199) 152 8 z z jm (of_decide_eq_true rfl)
    (by decide) (by rw [jm]; exact Scan.read_eight _ _ _) jr
  refine last.forget fun q mem => ?_
  simp only [base, List.mem_cons] at mem ⊢
  tauto

end BtcLean.Impl.ISA.X86.Segwit
