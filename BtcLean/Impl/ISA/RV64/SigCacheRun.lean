import BtcLean.Impl.ISA.RV64.MethodStage
import BtcLean.Impl.ISA.RV64.SigCacheCheck
import BtcLean.Impl.ISA.RV64.SigCacheRecord

/-!
  # Every run of the method checkSignature of btcd's signature cache on RV64

  The method returns the verdict of verifySigCheck for the same check. On a hit
  the cache answers, and the contract of Exists says that the check passes, so
  the verdict is true as well.

  The contract of the ECDSA package does not mention the cache of the type
  assertion for SHA-256, and the one of the Schnorr package does. A relation
  `T` between two memories carries what verifySigCheck adds in each case.

  Checked claims:
  * The method returns the verdict of verifySigCheck. Apart from the runtime it
    writes only its argument slots.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.HashSet (moveJump)
open BtcLean.Impl.ISA.RV64.Method (Layout Runs)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (quad words)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigCache (Valid)

/-- A relation between two memories that every effect of Go code gives, and
that holds for two steps in a row if it holds for each. -/
structure Carries (p : Permissions) (H : GoHeap) (T : Memory → Memory → Prop) : Prop where
  /-- Every effect gives it. -/
  effect : ∀ {sp : Word} {rs : List (Word × Nat)} {cost : Nat} {m heap : Memory},
    GoEffect p writerAssert H sp rs cost m heap → T m heap
  /-- Two steps in a row. -/
  trans : ∀ {m heap out : Memory}, T m heap → T heap out → T m out

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g a : Word} {depth cost more dc dv fee feeV : Nat} {I : Word → Prop}
  {start first m heap : Memory} {l l' : Fields} {s : State} {key sig hash : List UInt8} {v : Bool}
  {T : Memory → Memory → Prop}

/-- A block starts with the current memory. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Method.Stage.desk
    (b : Method.Stage p H L rs sp g depth I start first l cost m) :
    Buffer.Stage p H L rs sp g depth I start m l 0 m := ⟨b.kept, .refl⟩

/-- The steps of a block follow those before it. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Method.Stage.after
    (b : Method.Stage p H L rs sp g depth I start first l cost m)
    (c : Buffer.Stage p H L rs sp g depth I start m l' more heap) :
    Method.Stage p H L rs sp g depth I start first l' (cost + more) heap :=
  ⟨c.kept, b.effect.trans c.effect.spent⟩

/-- Four known words that were copied from the local hash hold its bytes. -/
private theorem copied {w : Nat → Word} (holds : ∀ f ∈ quad 8 w, readLE heap (sp + word f.1) f.2.1 =
      f.2.2) (same : w = words m (sp + word 96))
    (bytes : ShaReply.argument m (sp + word 96) 32 = hash) : Stored (sp + 8) hash heap := by
  have eq : ShaReply.argument heap (sp + word 8) 32 = hash := by
    refine Eq.trans (Taproot.argument_words fun i hi => ?_) bytes
    rw [Taproot.quad_words holds i hi, same]
  intro i hi
  have at_ : (ShaReply.argument heap (sp + word 8) 32)[i]'(by rw [eq]; exact hi) = hash[i] := by
    simp only [eq]
  simp only [ShaReply.argument, List.getElem_ofFn] at at_
  rw [← at_]
  rfl

/-- Every run of the method returns the verdict `v` of verifySigCheck. The
verdict is true exactly if the check passes. -/
theorem method_run (carries : Carries p H T)
    (enter : GoEnter p H depth 24 here btcdRV64SigCacheCheck I start s)
    (cache : Cache p lib H dc fee I start (s.regs 10)) (moves : Moves p lib)
    (move : Linked p I start (btcdRV64MemmoveBase, btcdRV64Memmove))
    (jump : Linked p I start moveJump)
    (code : Linked p I start (btcdRV64VerifySigCheckBase, btcdRV64VerifySigCheck))
    (deep : 136 + dc ≤ depth ∧ 136 + dv ≤ depth) (cached : writerAssert.Cached p H s.mem)
    (record : CheckRecord (fun x => p.readable x ∧ I x) start (s.regs 11) key sig hash)
    (size : hash.length = 32)
    (verify : ∀ t, GoEnter p H dv 8 btcdRV64VerifySigCheckBase btcdRV64VerifySigCheck I start t →
      t.regs 10 = s.regs 11 → writerAssert.Cached p H t.mem → feeV ≤ H.room t.mem →
      Served p lib (fun w => Back t w ∧ w.regs 10 &&& 0xff = (if v then 1 else 0) ∧
        GoSpent H (t.regs 2) [] feeV t.mem w.mem ∧ T t.mem w.mem) t)
    (sure : Valid hash sig key ↔ v = true) (room : fee + feeV + fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ t.regs 10 = (if v then 1 else 0) ∧
      GoSpent H (s.regs 2) [(s.regs 2 + 8, 16)] (fee + feeV + fee) s.mem t.mem ∧
      T s.mem t.mem) s := by
  obtain ⟨sp, down, run, b, close⟩ := Method.Stage.place (L := layout) (d := depth - 136)
    (rs := []) enter (show 136 + (depth - 136) ≤ depth by omega) (by decide)
  -- The words of the record.
  have keySize := record.key.size
  have sigSize := record.sig.size
  have hashSize := record.hash.size
  rw [BitVec.add_assoc] at keySize sigSize hashSize
  rw [size] at hashSize
  have wanted : Segwit.Holds start (s.regs 11) (asked (readLE start (s.regs 11 + 8) 8)
      (word key.length) (readLE start (s.regs 11 + 8 + 16) 8) (readLE start (s.regs 11 + 56) 8)
      (word sig.length) (readLE start (s.regs 11 + 56 + 16) 8)) := by
    intro f mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, keySize, by rw [BitVec.add_assoc]; rfl, rfl, sigSize, by
      rw [BitVec.add_assoc]; rfl]
  have digest : Segwit.Holds start (s.regs 11)
      [(80, 8, readLE start (s.regs 11 + 80) 8), (88, 8, 32)] := by
    intro f mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    exacts [rfl, hashSize]
  have source := record.hash.span
  rw [size] at source
  have apart : readLE start (s.regs 11 + 80) 8 ≠ sp + word 96 := by
    intro same
    have far := b.kept.frame.apart (off := 96) (k := 32) (source.mono fun _ h => h.2)
      (show 96 + 32 ≤ 160 by decide) 0 (by decide)
    rw [BitVec.add_zero, same] at far
    simp at far
  -- The return with the result `r`.
  have done {l : Fields} {cost : Nat} {m : Memory} {t : State} {r : Bool}
      (b : Method.Stage p H layout [] sp (s.regs 27) (depth - 136) I start s.mem l cost m)
      (kept : T s.mem m) (le : cost ≤ fee + feeV + fee) (eq : r = v)
      (ends : Runs (s.regs 1) (sp + word 136) (s.regs 27) t ∧
        t.regs 10 = (if r then 1 else 0) ∧ t.mem = m) :
      Back s t ∧ t.regs 10 = (if v then 1 else 0) ∧
        GoSpent H (s.regs 2) [(s.regs 2 + 8, 16)] (fee + feeV + fee) s.mem t.mem ∧
        T s.mem t.mem := by
    obtain ⟨run, bit, rfl⟩ := ends
    have ⟨back, spent⟩ := close (b.weaken le) run
    exact ⟨back, by rw [bit, eq], by simpa using spent, kept⟩
  refine .block (invoke b.desk cache.check jump run rfl rfl rfl record.span record.aligned digest
    apart) fun t1 ⟨c1, at1, u10, u11, u12⟩ => ?_
  refine c1.moved moves at1 move (by decide) 96 u10 u11 (n := 32) (by rw [u12]; rfl)
    (of_decide_eq_true rfl) (.inl (by decide)) (source.mono fun _ h => h.1)
    fun t2 run2 c2 same => ?_
  have bytes : ShaReply.argument t2.mem (sp + word 96) 32 = hash := by
    have value := record.hash.bytes
    rw [size] at value
    refine Eq.trans ?_ value
    unfold ShaReply.argument
    congr 1
    funext i
    refine congrArg UInt8.ofBitVec ((same i i.isLt).trans ?_)
    exact c1.kept.frame.same _ (source.2 i i.isLt).2
  refine .block (lookup (c2.known 96 (by decide)) cache.check run2 record.span record.aligned
    wanted) fun t3 ⟨c3, at3, v10, v11, v12, v13, v14, v15, v16⟩ => ?_
  have stack3 := at3.run.stack
  have left3 := c3.effect.grown.room
  have sigArg := record.sig.arg c3.kept.frame (d := dc) (top := 96) (by dsimp only; omega)
    (show 96 ≤ 160 by decide) rfl
  have keyArg := record.key.arg c3.kept.frame (d := dc) (top := 96) (by dsimp only; omega)
    (show 96 ≤ 160 by decide) rfl
  refine (cache.finds hash sig key t3 (at3.enter c3.kept.frame cache.existsCode (d := dc)
    (by omega) (by decide) (by decide)) v10 size
    (by
      rw [stack3]
      exact copied (fun f mem => c3.kept.holds f (List.mem_append_left _ mem)) rfl bytes)
    (by rw [stack3, v11, v12, v13]; exact sigArg) (by rw [stack3, v14, v15, v16]; exact keyArg)
    (by omega)).bind fun t4 ⟨back4, valid4, effect4⟩ => ?_
  have c4 := (c3.forget fun q mem => List.mem_append_right _ mem).called at3 effect4
    (of_decide_eq_true rfl) (by decide)
  have run4 := at3.back back4
  by_cases hit : t4.regs 10 &&& 0xff = 0
  · refine RV64.Served.block (missed (a := s.regs 11) c4 cache.check (by field_mem) run4 hit)
      fun t5 ⟨c5, at5, w10⟩ => ?_
    have left5 := c5.effect.grown.room
    refine (verify t5 (at5.enter c5.kept.frame code (d := dv) (by omega) (by decide) (by decide))
      w10 (c5.effect.cached cached) (by omega)).bind fun t6 ⟨back6, bit6, spent6, kept6⟩ => ?_
    rw [at5.run.stack] at spent6
    have b6 := (b.after c5).step (qs := []) spent6 nofun nofun
    have keeps := carries.trans (carries.effect c5.effect) kept6
    have run6 := at5.back back6
    cases v with
    | false =>
      exact RV64.Served.block (rejected b6.desk cache.check (by field_mem) enter.even run6 bit6)
        fun t7 ends => .done (done (r := false) b6 keeps (by omega) rfl ends)
    | true =>
      refine RV64.Served.block (accepted b6.desk cache.check run6 record.span record.aligned wanted
        (by rw [bit6]; decide)) fun t7 ⟨c7, at7, x10, x11, x12, x13, x14, x15, x16⟩ => ?_
      have stack7 := at7.run.stack
      have left6 := b6.effect.grown.room
      have left7 := c7.effect.grown.room
      have sigArg := record.sig.arg c7.kept.frame (d := dc) (top := 96) (by dsimp only; omega)
        (show 96 ≤ 160 by decide) rfl
      have keyArg := record.key.arg c7.kept.frame (d := dc) (top := 96) (by dsimp only; omega)
        (show 96 ≤ 160 by decide) rfl
      refine (cache.adds hash sig key t7 (at7.enter c7.kept.frame cache.addCode (d := dc)
        (by omega) (by decide) (by decide)) x10 size
        (by
          rw [stack7]
          exact copied (fun f mem => c7.kept.holds f (List.mem_append_left _ mem)) rfl bytes)
        (by rw [stack7, x11, x12, x13]; exact sigArg)
        (by rw [stack7, x14, x15, x16]; exact keyArg) (sure.mpr rfl)
        (by omega)).bind fun t8 ⟨back8, effect8⟩ => ?_
      have c8 := (c7.forget fun q mem => List.mem_append_right _ mem).called at7 effect8
        (of_decide_eq_true rfl) (by decide)
      exact RV64.Served.block (added c8 cache.check (by field_mem) enter.even (at7.back back8))
        fun t9 ends => .done (done (r := true) (b6.after c8)
          (carries.trans keeps (carries.effect c8.effect)) (by omega) rfl ends)
  exact RV64.Served.block (found c4 cache.check (by field_mem) enter.even run4 hit) fun t5 ends =>
    .done (done (r := true) (b.after c4) (carries.effect c4.effect) (by omega)
      (sure.mp (valid4 hit)).symm ends)

end BtcLean.Impl.ISA.RV64.SigCache
