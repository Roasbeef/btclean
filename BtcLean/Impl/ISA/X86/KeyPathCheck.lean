import BtcLean.Impl.ISA.X86.KeyPathCall
import BtcLean.Impl.ISA.X86.KeyPathOpen

/-!
  # The key spend inside verifyWitnessProgram on x86-64

  With the Taproot data in the engine, the function calls
  verifyTaprootKeySpend once and returns its verdict.

  Checked claims:
  * The error is nil exactly if checkSchnorrSignature of Script accepts the
    signature under the program.
  * After a nil error the Taproot data has the mark that the spend succeeds.
  * Of the engine only the pointer to the Taproot data has changed.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner inner)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (Wide)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (read_kept)
open BtcLean.Impl.ISA.X86.Taproot (BuildTools KeySpend spend spendCost spendRun handed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

set_option maxRecDepth 32768

/-- The result of verifyWitnessProgram for a key spend. The memory was `m` at the
entry. -/
structure KeyPassed (p : Permissions) (H : GoHeap) (I : Word → Prop) (m : Memory) (vm o : Word)
    (ok : Prop) (t : State) : Prop where
  /-- The error is nil exactly if the signature is valid. -/
  verdict : t.regs 0 = 0 ↔ ok
  /-- The Taproot data can be read, and lies outside the engine and the inputs. -/
  object : Span p.readable o 72 ∧ o.toNat % 8 = 0 ∧ o ≠ 0 ∧ DisjointRead o 72 vm 440 ∧
    ∀ x, I x → 72 ≤ (x - o).toNat
  /-- It can be written, was free at the entry and is in use now. -/
  new : Span p.writable o 72 ∧ (∀ i, i < 72 → ¬H.live m (o + word i)) ∧
    ∀ i, i < 72 → H.live t.mem (o + word i)
  /-- The engine holds it. -/
  held : readLE t.mem (vm + 424) 8 = o
  /-- After a nil error it has the mark that the spend succeeds. -/
  marked : t.regs 0 = 0 → readLE t.mem (o + 64) 1 = 1

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {g sp link vm wit cap o data len room : Word} {d depth e fee most n : Nat} {t : State}
  {m : Memory}
  {ctx : SpendContext} {witness : List (List UInt8)} {key sig : List UInt8}

/-- From the new object every run calls the Schnorr check once and returns its
verdict. -/
theorem checkRun (h : Filled p H sp g d I vm o wit cap link data len room n 1 m t)
    (code : Linked p I m (verify, btcdAMD64VerifyWitnessProgram))
    (spendCode : Linked p I m (spend, btcdAMD64VerifyTaprootKeySpend))
    (tools : BuildTools p lib H depth I m e fee most) (deep : 16 ≤ e ∧ e + 720 ≤ d)
    (own : Seat p H ⟨sp, d, 424⟩ I vm m) (canonical : link.toNat < 2 ^ 47)
    (rows : Span (fun x => p.readable x ∧ I x) wit 24)
    (args : KeySpend p lib H e fee (Wide I vm) m (passed m vm wit) (pushed m vm) ctx witness key
      sig most)
    (left : H.charge 72 + spendCost H fee (annex? witness) ≤ H.room m) :
    Served p lib (fun t => Runs link (sp + 392) g t ∧
      GoEffect p writerAssert H sp (touched vm sp)
        (H.charge 72 + spendCost H fee (annex? witness)) m t.mem ∧
      KeyPassed p H I m vm o (ctx.checkSchnorrSignature (annex? witness) none sig key = .ok ())
        t) t := by
  have user := tools.parse.user
  have wideIn : ∀ x, I x → Wide I vm x := fun _ => .inl
  have toAll : ∀ x, Wide I vm x → (I x ∨ Inner vm 440 x) ∨ Inner o 72 x := fun x mem =>
    .inl (mem.imp_right fun h => Nat.lt_trans h (by decide))
  have move {c : Word × Array (BitVec 8)} (l : Linked p I m c) :
      Linked p (fun x => (I x ∨ Inner vm 440 x) ∨ Inner o 72 x) t.mem c :=
    ⟨l.1, l.2.1.mono fun x mem => toAll x (wideIn x mem),
      fun i hi => (h.same _ (wideIn _ (l.2.1.2 i hi))).trans (l.2.2 i hi)⟩
  have low (off : Nat) (fits : off + 8 ≤ 424) :
      readLE t.mem (vm + word off) 8 = readLE m (vm + word off) 8 := by
    refine read_kept h.same (Span.mono ?_ fun x mem => mem)
    refine ⟨by have := (own.read.field off 8 (by omega)).1; omega, fun i hi => .inr ?_⟩
    change (vm + word off + word i - vm).toNat < 424
    dsimp only [word]
    bv_omega
  have row (off : Nat) (fits : off + 8 ≤ 24) :
      readLE t.mem (wit + word off) 8 = readLE m (wit + word off) 8 :=
    read_kept h.same ((rows.mono fun _ h => .inl h.2).field off 8 fits)
  have row0 := row 0 (by decide)
  rw [show wit + word 0 = wit from BitVec.add_zero _] at row0
  have start : InVerify p H sp g d (fun x => (I x ∨ Inner vm 440 x) ∨ Inner o 72 x) t.mem t.mem
      (Runs (verify + 2757) sp g) (keeping link vm) 0 t :=
    ⟨h.run, h.frame, .refl, by
      intro q mem
      simp only [keeping, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      exacts [h.slots.1, h.slots.2], by
      intro q mem
      simp only [keeping, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> dsimp only <;> omega, h.cached⟩
  refine .block (from_pc h.run.pc (oneRun ((move code).now h.frame) code.1 h.args.2.1))
    fun v ⟨vpc, vk, v9, v13, same⟩ => ?_
  have hv := start.goto (h.run.next vpc vk) same
  refine .block (callRun user (move code) hv (by omega) own.read (rows.mono fun _ h => h.1)
    (v9.trans h.args.1) (v13.trans h.args.2.2)) fun u ⟨hu, regs⟩ => ?_
  rw [same] at hu regs
  have sameU : ∀ x, (I x ∨ Inner vm 440 x) ∨ Inner o 72 x → u.mem x = t.mem x :=
    hu.locals.frame.same
  have argsU : KeySpend p lib H e fee (fun x => (I x ∨ Inner vm 440 x) ∨ Inner o 72 x) u.mem u.regs
      (pushed t.mem vm) ctx witness key sig most := by
    refine args.kept (fun x mem => (sameU x (toAll x mem)).trans (h.same x mem)) toAll ?_ ?_
    · intro k mem
      rw [regs k mem]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [low 392 (by decide), low 408 (by decide), low 400 (by decide), row 8 (by decide),
        row0, row 16 (by decide), rfl, low 72 (by decide), low 96 (by decide)]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨low 104 (by decide), low 112 (by decide), low 88 (by decide)⟩
  have total := h.effect.grown.room
  have total' := hu.locals.effect.grown.room
  have toolsU := tools.carry (less := d - 616) (fun x mem => toAll x (wideIn x mem))
    (fun x mem => (sameU x (toAll x (wideIn x mem))).trans (h.same x (wideIn x mem))) (by omega)
  have codeU : Linked p (fun x => (I x ∨ Inner vm 440 x) ∨ Inner o 72 x) u.mem
      (spend, btcdAMD64VerifyTaprootKeySpend) :=
    ⟨spendCode.1, (move spendCode).2.1, (move spendCode).now hu.locals.frame⟩
  refine (spendRun toolsU codeU argsU
    (fun q mem => hu.locals.holds q (List.mem_append_left _ mem)) hu.run
    (hu.locals.frame.rebase.enter le_rfl (by dsimp only; decide)) hu.locals.cached deep
    (by omega)).bind ?_
  rintro w ⟨runs, verdict, effect⟩
  have hw := (hu.locals.forget (l' := keeping link vm)
    fun q mem => List.mem_append_right _ mem).step (os := []) (rs := [(32, 72)]) effect
      (fun _ no => by cases no) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      (List.forall_mem_singleton.mpr (by dsimp only; omega))
  have fw := hw.frame
  have saved : readLE w.mem (sp + 392) 8 = vm := hw.holds (392, 8, vm) (by simp [keeping])
  have back : readLE w.mem (sp + 384) 8 = link := hw.holds (384, 8, link) (by simp [keeping])
  have view : UserSpan p.readable sp 424 := user.read (fw.held.base fw.held.read)
  have codeW := (move code).now fw
  have held : readLE w.mem (vm + 424) 8 = o :=
    (fw.read ((inner (off := 424) (size := 8) own.read.1 (by decide)).mono fun _ => .inl)).trans
      h.held
  have new := h.new.after hw.effect.grown
  have late : GoEffect p writerAssert H sp (touched vm sp) (spendCost H fee (annex? witness))
      t.mem w.mem := by
    refine (hw.effect.mono fun r mem => ?_).weaken (by omega)
    simp only [verifyArea, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨(sp, 384), by simp, 0, rfl, le_rfl⟩
    exact ⟨_, by simp, .refl _⟩
  have whole := h.effect.trans late
  have gap : DisjointRead o 72 sp 424 := by
    have k := (h.new.frame h.frame (off := 0) (l := 424) le_rfl).flip
    rwa [show sp + word 0 = sp from BitVec.add_zero _] at k
  by_cases nil : w.regs 0 = 0
  · refine Served.block (from_pc runs.pc (acceptRun codeW code.1
      (fun i hi => h.new.apart _ (code.2.1.2 i hi)) view (user.read own.read)
      (user.write h.new.write) gap runs.stack nil saved held back canonical))
      fun x ⟨xpc, x4, x14, x46, x47, x0, xm⟩ => .done ?_
    have ch : Changes [(o, 72)] w.mem x.mem := by
      rw [xm]
      exact .store (off := 64) (List.mem_singleton_self _) (by decide) rfl _ _
    have mine : GoEffect p writerAssert H sp [(o, 72)] 0 w.mem x.mem :=
      new.own (List.mem_singleton_self _) ch
    refine ⟨⟨xpc, x4, x14.trans runs.thread, x46.trans runs.low, x47.trans runs.high⟩,
      whole.absorb h.free (new.own (List.mem_cons_self ..) ch), by rw [x0, ← verdict, nil],
      ⟨h.new.read, h.place.1, h.place.2.1, h.place.2.2, h.new.apart⟩,
      ⟨h.new.write, h.free, fun i lt => mine.grown.live _ (new.safe.2 i lt).live⟩,
      (ch.read (.single (h.place.2.2.field 424 8 (by decide)))).trans held, fun _ => ?_⟩
    rw [xm]
    simp [readLE, storeLE]
  refine Served.block (from_pc runs.pc (rejectRun codeW code.1 view runs.stack nil back canonical))
    fun x ⟨xpc, x4, x14, x46, x47, x0, x3, xm⟩ => .done ?_
  exact ⟨⟨xpc, x4, x14.trans runs.thread, x46.trans runs.low, x47.trans runs.high⟩,
    by rw [xm]; exact whole, by rw [x0]; exact verdict,
    ⟨h.new.read, h.place.1, h.place.2.1, h.place.2.2, h.new.apart⟩,
    ⟨h.new.write, h.free, fun i lt => by rw [xm]; exact (new.safe.2 i lt).live⟩,
    by rw [xm]; exact held,
    fun zero => absurd (x0.symm.trans zero) nil⟩

end BtcLean.Impl.ISA.X86.WitnessKeyPath
