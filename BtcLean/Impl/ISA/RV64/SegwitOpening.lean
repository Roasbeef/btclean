import BtcLean.Impl.ISA.RV64.SegwitOutpoint
import BtcLean.Impl.ISA.RV64.SegwitSaved
import BtcLean.Impl.ISA.RV64.SegwitStores

/-!
  # The first steps of the btcd BIP143 serializer on RV64

  The serializer saves its arguments, allocates eight bytes of scratch, writes
  the version and allocates the zero hash. After that the state of a stage
  holds.

  Checked claims:
  * The message then has the four bytes of the version.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend (TxRead.body)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z b c : Word}
  {depth e fee cost i : Nat} {I : Word → Prop} {start first m : Memory} {v : Args}
  {raw msg : List UInt8} {l : Fields} {s u : State} {post : State → Prop}

/-- The captured values are inputs. -/
theorem Args.Captured.now {A : StackArea} (h : v.Captured start c) (span : Span I c 72)
    (f : GoFrame p H A g I start m) : v.Captured m c := by
  have keep (off k : Nat) (fits : off + k ≤ 72) :
      readLE m (c + word off) k = readLE start (c + word off) k := f.read (span.field off k fits)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨(keep 8 8 (by decide)).trans h1, (keep 16 4 (by decide)).trans h2,
    (keep 24 8 (by decide)).trans h3, (keep 32 8 (by decide)).trans h4,
    (keep 40 8 (by decide)).trans h5, (keep 48 8 (by decide)).trans h6,
    (keep 56 8 (by decide)).trans h7, (keep 64 8 (by decide)).trans h8⟩

/-- The serializer asks for an object before the stage begins. -/
private theorem Seat.ask (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (env : Env p lib H depth I start e fee v raw i) (k : GoType)
    (asks : CheckedArrives p s (Asks k b sp g m)) (same : s.mem = m) (even : b &&& ~~~1 = b)
    (room : cost + H.charge k.size ≤ H.room first) (avoid : Avoid l [(8, 8)])
    (next : ∀ t q, Resumes b sp g t → t.regs 10 = q → Own p H sp d depth I first q k.size t.mem →
      (∀ j, j < k.size → ¬H.live s.mem (q + word j)) → (∀ j, j < k.size → t.mem (q + word j) = 0) →
      H.Grown (H.charge k.size) s.mem t.mem →
      Seat p H sp g tab d depth I start first l (cost + H.charge k.size) msg t.mem →
      Served p lib post t) : Served p lib post s := by
  subst same
  refine .block asks fun t ⟨⟨tpc, t1, t2, t27, tm⟩, t10⟩ => ?_
  refine .block (GoType.jump (r := t.regs) (m := t.mem) (by rw [tm]; exact env.jump.now h.frame)
    env.jump.1 |> from_pc tpc) fun u ⟨upc, u1, u2, u27, u10, um⟩ => ?_
  exact h.make k env.makes env.deep env.object (env.types k)
    ⟨upc, u1.trans t1, u2.trans t2, u27.trans t27, um.trans tm⟩ (u10.trans t10) even room avoid
    fun t q back at10 own free free' zero effect seat =>
      next t q back at10 ⟨own, h.sink.toGoOwned.miss free, free'⟩ free zero effect.grown seat

/-- The serializer runs from its entry to the first hash. -/
theorem Env.opening (env : Env p lib H depth I start e fee v raw i)
    (frame : GoFrame p H ⟨sp, depth, 224⟩ g I start s.mem) (pc : s.pc = here)
    (stack : s.regs 2 = sp + 200) (thread : s.regs 27 = g) (closure : s.regs 26 = c)
    (access : c.toNat % 8 = 0 ∧ Span p.readable c 72 ∧ Span I c 72) (args : v.Captured start c)
    (sink : GoSink p H ⟨sp, depth, 224⟩ I (s.regs 11) [] s.mem)
    (table : writerAssert.Table p H s.mem (s.regs 10)) (cached : writerAssert.Cached p H s.mem)
    (room : H.charge 8 + H.charge 32 ≤ H.room s.mem)
    (next : ∀ t o z, t.regs 10 = z →
      Stage p H sp g (s.regs 10) (s.regs 11) depth I start s.mem o z (here + 170)
        (base (s.regs 1) (s.regs 10) (s.regs 11) o z v) (H.charge 8 + H.charge 32) 4
        (Codec.encode (TxRead.body start v.tx).version) t → Served p lib post t) :
    Served p lib post s := by
  have first := (Seat.begin frame sink table cached).opened (link := s.regs 1) (v := v)
  have guard : (readLE s.mem (g + 16) 8).toNat < (sp + 128).toNat := by
    have bound := frame.bound
    have nest := env.nested
    have top := (frame.held.base frame.held.write).1
    dsimp only at bound top
    rw [frame.read frame.guard.2.2, BitVec.toNat_add]
    change _ < (sp.toNat + 128) % 2 ^ 64
    omega
  refine .block (prologue (r := s.regs) (env.code.now frame) env.code.1 frame stack thread closure
    guard access (args.now access.2.2 frame) |> from_pc pc) fun t ⟨tpc, t1, t2, t27, t10, tm⟩ => ?_
  rw [← tm] at first
  refine first.ask env .eight ⟨t, .refl, ⟨tpc, t1, t2, t27, rfl⟩, t10⟩ rfl (by decide)
    (by change 0 + H.charge 8 ≤ _; omega) (of_decide_eq_true rfl) fun u o back a0 own _ _ _ h => ?_
  obtain ⟨upc, u2, u27⟩ := back
  refine .block (saveScratch (r := u.regs) h env.code u2 |> from_pc upc) fun w at_ => ?_
  subst a0
  obtain ⟨m1, e1⟩ : ∃ m1, m1 = storeLE 8 u.mem (sp + 184) (u.regs 10) := ⟨_, rfl⟩
  rw [← e1] at at_
  subst at_
  have h1 := h.save (w := u.regs 10) (x := u.regs 10) 184 8 (of_decide_eq_true rfl) (by decide)
    (Scan.read_eight _ _ _)
  change Seat p H sp g _ _ depth I start _ _ _ _ (storeLE 8 u.mem (sp + 184) (u.regs 10)) at h1
  rw [← e1] at h1
  have own1 := own.after (stored h (off := 184) (by decide) e1)
  have field := env.header 0 4 (by decide) (.inl rfl) rfl
  have whole := env.header 0 8 (by decide) (.inr rfl) rfl
  rw [show v.tx + word 0 = v.tx from BitVec.add_zero _] at field whole
  have txAt : readLE m1 (sp + 128) 8 = v.tx := h1.holds (128, 8, v.tx) (by unfold saved; field_mem)
  refine .block (storeVersion (r := u.regs) h1 env.code u2 txAt field.1
    ⟨by have := own1.1.write.1; dsimp only [GoType.size] at this; omega,
      fun j hj => own1.1.write.2 j
      (Nat.lt_of_lt_of_le hj (by decide))⟩)
    fun x ⟨xpc, x2, x27, x10, xm⟩ => ?_
  have writes : Changes [(u.regs 10, 8)] m1 x.mem := by
    rw [xm]
    exact .store (off := 0) (List.mem_singleton_self _) (by decide) (BitVec.add_zero _).symm _ _
  have e2 : GoEffect p writerAssert H sp [(u.regs 10, 8)] 0 m1 x.mem :=
    own1.1.own (List.mem_singleton_self _) writes
  have h2 := h1.step (rs := []) e2 own1.2.2 own1.1 own1.2.1 (of_decide_eq_true rfl)
    (fun _ mem => by cases mem)
  have own2 := own1.after e2.grown
  have value : ShaReply.argument x.mem (u.regs 10) 4 =
      Codec.encode (TxRead.body start v.tx).version := by
    rw [xm]
    refine stored4 _ _ ?_
    rw [show readLE m1 v.tx 4 = readLE start v.tx 4 from h1.frame.read field.2]
    change BitVec.truncate 32 (readLE start v.tx 4) = BitVec.truncate 32 (readLE start v.tx 8)
    simp only [readLE]
    bv_decide
  refine .block (sendVersion (r := x.regs) h2 env.code x2 (x27.trans u27)
    (h2.holds (208, 8, s.regs 10) (by unfold saved; field_mem))
    (h2.holds (216, 8, s.regs 11) (by unfold saved; field_mem)) |> from_pc xpc)
    fun y ⟨at_, sends⟩ => ?_
  rw [x10] at sends
  have half {P : Word → Prop} (span : Span P (u.regs 10) 8) : Span P (u.regs 10) 4 :=
    ⟨by have := span.1; omega, fun j hj => span.2 j (by omega)⟩
  refine h2.write (input := Codec.encode (TxRead.body start v.tx).version) (cap := 8) env.sha
    env.deep env.append at_ sends (by decide) (show 4 ≤ 8 by decide)
    ⟨half own2.1.read, half own2.1.safe, half own2.1.off⟩
    (fun j hj => own2.2.1.flip j (Nat.lt_of_lt_of_le hj (show 4 ≤ 8 by decide))) value
    (show 0 + 4 < 2 ^ 61 by decide) (of_decide_eq_true rfl) fun w back effect h3 => ?_
  have own3 := own2.after effect.grown
  refine h3.ask env .hash (askZero (r := w.regs) h3 env.code back.2.1 back.2.2 |> from_pc back.1)
    rfl (by decide) (by change 0 + H.charge 8 + 0 + H.charge 32 ≤ _; omega) (of_decide_eq_true rfl)
    fun k z back a0 ownz free zero grown h4 => ?_
  have own4 := own3.after grown
  have stage : Stage p H sp g (s.regs 10) (s.regs 11) depth I start s.mem (u.regs 10) z (here + 168)
      ((184, 8, u.regs 10) :: saved (s.regs 1) (s.regs 10) (s.regs 11) v) (H.charge 8 + H.charge 32)
      4 (Codec.encode (TxRead.body start v.tx).version) k := by
    refine ⟨back.1, back.2.1, back.2.2, ?_, show 4 ≤ 4 from le_rfl, own4, ownz, zero,
      (own3.1.miss free).flip⟩
    have cost : 0 + H.charge GoType.eight.size + 0 + H.charge GoType.hash.size =
        H.charge 8 + H.charge 32 := by
      change 0 + H.charge 8 + 0 + H.charge 32 = _
      omega
    rw [← cost]
    exact h4
  refine .block (saveZero (r := k.regs) stage.seat env.code stage.stack |> from_pc stage.pc)
    fun j at_ => next j (u.regs 10) z (by rw [at_]; exact a0) ?_
  rw [a0] at at_
  have last := stage.put (t := j) (b := here + 170) 176 8 z z (by rw [at_]; rfl)
    (of_decide_eq_true rfl)
    (by decide) (by rw [at_]; exact Scan.read_eight _ _ _)
    ⟨by rw [at_], by rw [at_]; exact stage.stack, by rw [at_]; exact stage.thread⟩
  refine last.forget fun q mem => ?_
  simp only [base, List.mem_cons] at mem ⊢
  tauto

end BtcLean.Impl.ISA.RV64.Segwit
